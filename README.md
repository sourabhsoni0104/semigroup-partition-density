# Numerical semigroup partitions have density zero

**PROVED · Unrefereed.** The proportion of integer partitions of
size at most $N$ whose profile defines a numerical semigroup tends to zero.
This proves Conjecture 8.1 of Hannah Constantin, Benjamin Houston-Edwards
and Nathan Kaplan, *Numerical Sets, Core Partitions, and Integer Points in
Polytopes*, arXiv:1509.06077v1 (2015), published in 2017.
[Source, §8, p. 22](https://arxiv.org/pdf/1509.06077v1#page=22)

## Exact statement and scope

Label the steps along the lower-right boundary of a partition, walking from
the lower left to the upper right, starting at zero. Continue to the right
forever. The labels of the horizontal steps form a set $T$ containing zero
with finite complement. A partition is counted when $x+y\in T$ for every
$x,y\in T$. Write $p(n)$ for the total number of partitions of $n$ and
$s(n)$ for the number passing this test. Include the empty partition.

**PROVED.** With $S'(N)=\sum_{n=0}^N s(n)$ and $P(N)=\sum_{n=0}^N p(n)$,
the source conjecture is $\lim_{N\to\infty}S'(N)/P(N)=0$. The proof
also gives the bound $O_\varepsilon(N^{-1/2+\varepsilon})$ for every
$\varepsilon>0$, both for this proportion and for $s(N)/p(N)$.
The exact asymptotic order of $s(N)$ and the separate question about
core partitions in Problem 8.2 are outside the claim. [Complete proof](PROOF.md)

The four-page manuscript gives the quantitative proof in Sections 1–3 and
the elementary proof checked by Lean in Appendix A.
[PDF](proof.pdf) · [LaTeX source](proof.tex)

## What Lean checks

**PROVED · COMPUTER-CHECKED.** The Lean 4.36.0 project proves the
following statements for arbitrary partition sizes.

| Declaration in `SemigroupDensity` | Statement |
|---|---|
| `conjecture_8_1` | The cumulative proportion of partitions with an additively closed boundary profile tends to zero. |
| `conjecture_8_1_gap_rows` | Among Young diagrams of at most $N$ boxes, the proportion associated to a numerical semigroup by the paper’s row-from-gap construction tends to zero. |
| `fixed_size_density_zero` | The proportion tends to zero even when only partitions of exactly $n$ are counted. |
| `doubling_bijection` | At every size $n$, partitions satisfying the doubling condition are in bijection with triples $(\mu,d,u)$ with all parts of $\mu$ at least three, $d\ge3$, $u\ge1$ and $\lvert\mu\rvert+du=n+3$. |
| `doubling_convolution` | The exact number satisfying the doubling condition is the divisor sum in equation (2). |

The elementary proof works by giving each qualifying partition $K$ possible
labels and encoding the result by a partition of the same size and one of
four tags. This proves $K s(n)\le4p(n)$ for every sufficiently large $n$,
for each positive $K$. The formal proof of convergence requires no analytic
assumption on the partition function. The stronger
$O_\varepsilon(n^{-1/2+\varepsilon})$ rates are proved on paper using
Hardy–Ramanujan. [Lean source](formal/SemigroupDensity.lean) · [Appendix A](proof.pdf#page=4)

## Why a single sum suffices

**PROVED.** Every numerical semigroup contains twice its smallest positive
member $m$. For any partition passing this test, locate $2m$ on its
boundary path. This location gives a reversible encoding by a partition
of the same size with no part of size two and a choice of a divisor of
its number of ones plus three. The divisor has few possible values, and
partitions missing the part two already have density $O(n^{-1/2})$.
[Bijection and estimates](PROOF.md)

## Reproduction

Run the following from the repository root with standard-library Python.

~~~sh
python3 results/semigroup-partition-density/verify.py
~~~

**COMPUTER-CHECKED.** The verifier enumerated all 451,501 partitions of
sizes zero through 44. Of these, 219,365 contained $2m$ and 51,861 defined
numerical semigroups. The exact fraction $51{,}861/451{,}501$ reproduces
Raja and Rashid's reported rounded proportion. At every individual size,
direct enumeration of the doubling test agreed with the independent
divisor convolution in equation (2). The inverse recovered the original
partition on each of the 219,365 inputs passing the doubling test. [Verifier](verify.py) ·
[Raja and Rashid, Remark 6.8](https://arxiv.org/html/2611.20832v1#S6.Thmtheorem8)

**COMPUTER-CHECKED.** The profile in Examples 2.1–2.2 of the original paper
gives $(4,2,2)$ and gaps $\{2,3,6\}$. Example 2.1 also lists $5$ in the
atom monoid. Its own definition excludes $5$, since $1\in T$ and
$5+1=6\notin T$. The proof uses the profile bijection. [Source, Examples
2.1–2.2](https://arxiv.org/pdf/1509.06077v1#page=5)

**COMPUTER-CHECKED.** The project pins both the Lean toolchain and the
mathlib revision. To build from a clean checkout and replay the compiled
module in Lean’s kernel, run the following from the repository root.

~~~sh
cd results/semigroup-partition-density/formal
lake exe cache get
lake build
lake env leanchecker --verbose SemigroupDensity
~~~

The build prints the axiom dependencies of the five declarations above.
Each uses only `propext`, `Classical.choice` and `Quot.sound`.
The source contains no proof placeholders or added axioms.
To rebuild the manuscript, run `tectonic proof.tex` in the directory
containing the LaTeX source.

## Prior work

Raja and Rashid proved a cumulative limsup bound of $1/2$ and explicitly
listed the zero limit as open on November 16, 2026. The November 28 search
found no earlier resolution in the sources checked. The search covered the
original version history, forward citations, public proof repositories,
OEIS, Erdős Problems and Formal Conjectures. Global priority is unverified.
[Raja and Rashid, §11(3)](https://arxiv.org/html/2611.20832v1#S11) ·
[Dated search record](../../targets/semigroup-partition-density.md)
