"""Check the profile correspondence and necessary doubling condition exactly."""
from fractions import Fraction


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def partitions(total, largest=None):
    if total == 0:
        yield ()
        return
    if largest is None:
        largest = total
    for first in range(min(total, largest), 0, -1):
        for rest in partitions(total - first, first):
            yield (first,) + rest


def gaps(parts):
    # Before the i-th vertical step from the bottom there are i vertical
    # steps (zero-based) and as many horizontal steps as the row length.
    return {width + i for i, width in enumerate(reversed(parts))}


def additive(gap_set):
    # A failed sum is a gap. Both summands then lie below that gap.
    for gap in gap_set:
        for x in range(1, gap // 2 + 1):
            if x not in gap_set and gap - x not in gap_set:
                return False
    return True


def source_examples():
    g = gaps((4, 2, 2))
    check(g == {2, 3, 6}, "Constantin et al., Examples 2.1–2.2")
    check(not additive(g), "1 + 1 is a gap in Example 2.2")
    atoms_below_7 = {a for a in range(7) if all(
        gap - a < 0 or gap - a in g for gap in g)}
    # The source includes 5 in the atom monoid, although 1 belongs to
    # the set and 5 + 1 = 6 is a gap.
    check(atoms_below_7 == {0, 4}, "atom monoid by its definition")
    g = gaps((4, 1, 1, 1))
    check(g == {1, 2, 3, 7} and additive(g), "Raja–Rashid, Figure 1")
    print("Profile examples agree. Example 2.1 has an atom-monoid typo.")


def check_round_trip(parts, gap_set, m):
    # j counts horizontal steps strictly before the step labeled 2m.
    j = sum(label not in gap_set for label in range(2 * m))
    d, u = j + 1, parts.count(j) + 1
    tail = tuple(x + (x < j) for x in parts if x != 1 and x != j)
    check(j >= 2 and all(x >= 3 for x in tail), ("invalid factor or tail", parts))
    check(sum(tail) + d * u == sum(parts) + 3, ("weight", parts))

    # Recover the second factor independently from n, the tail and the divisor.
    quotient, remainder = divmod(sum(parts) + 3 - sum(tail), d)
    check(remainder == 0 and quotient >= 1, ("divisibility", parts))
    recovered = [x - (x < d) for x in tail] + [j] * (quotient - 1)
    ones = j - 2 + sum(x <= j for x in recovered)
    inverse = tuple(sorted(recovered + [1] * ones, reverse=True))
    check(inverse == parts, ("inverse", parts, inverse))


def direct_counts(limit):
    total, double, semigroup = [], [], []
    for n in range(limit + 1):
        count = meets_double = is_semigroup = 0
        for parts in partitions(n):
            count += 1
            g = gaps(parts)
            m = 1
            while m in g:
                m += 1
            closed = additive(g)
            meets = 2 * m not in g
            check(not closed or meets, f"closure obstruction failed at {parts}")
            if meets:
                check_round_trip(parts, g, m)
            meets_double += meets
            is_semigroup += closed
        total.append(count)
        double.append(meets_double)
        semigroup.append(is_semigroup)
    return total, double, semigroup


def factor_counts(limit):
    counts = [0] * (limit + 1)
    for d in range(3, limit + 1):
        for multiple in range(d, limit + 1, d):
            counts[multiple] += 1
    return counts


def partition_counts(limit, minimum):
    counts = [1] + [0] * limit
    for part in range(minimum, limit + 1):
        for n in range(part, limit + 1):
            counts[n] += counts[n - part]
    return counts


def divisor_check(total, double):
    limit = len(total) - 1
    p = partition_counts(limit, 1)
    h = partition_counts(limit, 3)
    divisors = factor_counts(limit + 3)
    check(total == p, "partition generator disagrees with Euler product")
    for n in range(limit + 1):
        predicted = sum(h[s] * divisors[n + 3 - s] for s in range(n + 1))
        check(double[n] == predicted, (n, double[n], predicted))
        no_twos = p[n] - (p[n - 2] if n >= 2 else 0)
        check(no_twos == sum(h[:n + 1]), f"padding identity, n={n}")
        check(predicted <= max(divisors[:n + 4]) * no_twos, f"bound, n={n}")
    print("Direct doubling counts agree with divisor convolution at every size through", limit)


def main():
    source_examples()
    total, double, semigroup = direct_counts(44)
    counts = (sum(total), sum(double), sum(semigroup))
    check(counts == (451501, 219365, 51861), "aggregate counts through size 44")
    density = Fraction(counts[2], counts[0])
    # Raja–Rashid give the cumulative ratio rounded to three decimal places.
    check(Fraction(229, 2000) <= density < Fraction(231, 2000),
          "Remark 6.8, rounded cumulative ratio")
    divisor_check(total, double)
    print("Through size 44 (all, doubling, semigroup):", counts)
    print("Encoding and inverse agree on all", counts[1], "doubling partitions.")
    print("Semigroup fraction:", density)


if __name__ == "__main__":
    main()
