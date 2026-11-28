# A doubling obstruction for numerical semigroup partitions

**PROVED · Unrefereed.** Write $p(n)$ for the partition number,
with $p(0)=1$ and $p(n)=0$ for $n<0$. Let $s(n)$ count the partitions of
$n$ whose numerical set, under the profile bijection, is closed under
addition. Put $P(N)=\sum_{n=0}^N p(n)$ and $S'(N)=\sum_{n=0}^N s(n)$.
For every $\varepsilon>0$, as $N\to\infty$,

$$
\frac{S'(N)}{P(N)}=O_\varepsilon(N^{-1/2+\varepsilon}).
$$

In particular, taking $\varepsilon=1/4$ proves Conjecture 8.1. The same
bound holds for $s(n)/p(n)$ at individual sizes. [Constantin, Houston-Edwards
and Kaplan, §8, p. 22](https://arxiv.org/pdf/1509.06077v1#page=22)

## 1. A necessary condition for closure

Let $b_i$ be the number of parts of size $i$ in a partition $\lambda$.
In its boundary path, label the steps $0,1,2,\dots$, starting at the
lower left and extending horizontally forever past the diagram. The labels
of horizontal steps form the associated numerical set $T$. List its
elements as $0=t_0<t_1<t_2<\cdots$. The horizontal step at label $t_j$
starts at horizontal coordinate $j$. Before this step the path has taken
$j$ horizontal steps and one vertical step for each row of width at most
$j$. Thus

$$
t_j=j+\sum_{i=1}^j b_i,\qquad m:=t_1=1+b_1 .
$$

The formula also applies past the end of the diagram and to the empty
partition. An additively closed $T$ contains $2m$. Let $c(n)$ count all
partitions of $n$ satisfying $2m\in T$. Then $s(n)\le c(n)$. When the
condition holds there is a unique $j\ge2$ with $t_j=2m$, equivalently

$$
b_1=j-2+\sum_{i=2}^j b_i. \tag{1}
$$

## 2. Counting the partitions that contain the double

Let $h(s)$ count partitions of $s$ with all parts at least three, including
the empty partition at $s=0$. Let $\tau_{\ge3}(r)$ count the positive
divisors of $r$ that are at least three. We claim the exact identity

$$
c(n)=\sum_{s=0}^n h(s)\,\tau_{\ge3}(n+3-s). \tag{2}
$$

Given $\lambda$ satisfying (1), put $d=j+1$ and $u=b_j+1$. Construct
$\mu$ by increasing each part of size $2,\dots,j-1$ by one, retaining
each part of size at least $j+1$, and dropping the ones and the parts of
size $j$. Its parts are all at least three. Substitution of (1) into
$n=\sum_{i\ge1}i b_i$ gives

$$
n=j-2+\sum_{i=2}^{j}(i+1)b_i+\sum_{i\ge j+1}i b_i,
\qquad n+3=|\mu|+du . \tag{3}
$$

Conversely, choose $\mu$ of size $s\le n$ with parts at least three and
a divisor $d\ge3$ of $n+3-s$. Set $j=d-1$ and $u=(n+3-s)/d$.
Decrease each part of $\mu$ of size less than $d$ by one, retain the
parts of size at least $d$, and insert $u-1$ parts of size $j$.
These steps recover all multiplicities from size two upwards. Insert the
number of ones specified by (1), a nonnegative integer since $j\ge2$.
Equation (3) gives total size $n$, and (1) ensures $t_j=2m$.
Uniqueness of $j$ and the two inverse constructions prove (2).

For example, $\lambda=(3,2,1,1,1)$ has size eight. Its first positive
horizontal labels are $4,6,8$, so the double of $4$ occurs at $j=3$.
The encoding gives $\mu=(3)$, $d=4$ and $u=2$, with $8+3=3+4\cdot2$.
In reverse the part $3$ of $\mu$ becomes a $2$, the factor $u$ supplies
one $3$, and (1) restores the three ones.

## 3. From the identity to the density

Write $D(x)=\max_{1\le r\le x}\tau(r)$ for the maximum ordinary divisor
count. Padding $\mu$ with $n-|\mu|$ ones is a bijection from the
partitions counted by $\sum_{s=0}^n h(s)$ to partitions of $n$ having
no part of size two. There are $b(n):=p(n)-p(n-2)$ such partitions,
since deleting one two counts the complementary class by $p(n-2)$.
Consequently (2) gives the finite bounds

$$
s(n)\le c(n)\le D(n+3)b(n),\qquad
S'(N)\le D(N+3)\bigl(p(N)+p(N-1)\bigr). \tag{4}
$$

The second inequality follows by summing the first and telescoping.

For completeness, $D(x)=O_\varepsilon(x^\varepsilon)$ for every
$\varepsilon>0$. For a prime $\ell$ with $\ell^\varepsilon\ge2$, an exponent
$a\ge0$ obeys $a+1\le 2^a\le\ell^{\varepsilon a}$. For each of the finitely
many smaller primes the ratios $(a+1)/\ell^{\varepsilon a}$ are bounded
over $a\ge0$. Multiplication over a prime factorization proves the bound
with a constant depending only on $\varepsilon$.

Use the Hardy–Ramanujan asymptotic
$p(n)\sim e^{\pi\sqrt{2n/3}}/(4\sqrt{3}\,n)$.
If $v=n+O(\sqrt n)$, then $v/n\to1$ and
$\sqrt v-\sqrt n=(v-n)/(\sqrt v+\sqrt n)$ stays bounded.
The ratio $p(v)/p(n)$ therefore stays bounded above and away from zero.
[Hardy and Ramanujan, *Asymptotic formulæ in combinatory analysis*](https://doi.org/10.1112/plms/s2-17.1.75)

Take $r=\lfloor\sqrt N\rfloor$. Since adding a one gives an injection
between successive sizes, $P(N)\ge(r+1)p(N-r)$. The ratio estimate
therefore gives $p(N)/P(N)=O(N^{-1/2})$. The cumulative bound of (4)
proves the asserted estimate and hence the conjectured zero limit.

For the individual-size assertion put $r=\lfloor\sqrt n\rfloor$. The
sequence $b(n)$ is nondecreasing by the same injection adding a one.
Sorting partitions of $n+2r$ by their number of twos gives

$$
p(n+2r)=\sum_{a=0}^{\lfloor(n+2r)/2\rfloor}b(n+2r-2a)
       \ge (r+1)b(n).
$$

Here the terms $0\le a\le r$ each contribute at least $b(n)$.
The ratio estimate with $v=n+2r$ gives $b(n)/p(n)=O(n^{-1/2})$.
Applying the first inequality of (4) completes the proof. $\square$

## 4. Elementary proof checked by Lean

**PROVED · COMPUTER-CHECKED.** The formal proof obtains the two zero
limits without an asymptotic for the partition function. Fix any positive
integer $K$. Put $C=4K+4$, $H=2(KC^2+K)+4$ and $T=H^3+C^2+1$.
For $n\ge T$, give each partition counted by $s(n)$ a ticket
$i\in\{0,\ldots,K-1\}$. Encode the partition as $(\mu,d,u)$ by Section 2.
The new output consists of one of four tags and a partition of $n$.
In each case this partition is built from a multiset $R$ of parts at least
three, $t$ twos and enough ones to reach $n$. The output determines $R$ and $t$.

If either factor is at least $C$, set $(x,y)=(d,u)$ when $u\ge C$, and
$(x,y)=(u,d)$ otherwise. Two tags distinguish the orders. Set
$R=\mu$ and $t=i+Kx$. Since $x\ge1$ and $y\ge4K+4$,
$2t+3\le2K+2Kx+1\le(4K+4)x\le xy$. Thus $|R|+2t\le n$.
Division of $t$ by $K$ recovers $x$ and $i$, and
$y=(n+3-|R|)/x$ recovers the other factor.

If $d,u<C$, the identity $|\mu|=n+3-du$ gives $|\mu|>H^3$. Take one
copy of the least part $e\ge H$ if one exists. Otherwise take $H$ copies
of the least size $e$ occurring at least $H$ times. Such a size exists in
the latter case because at most $H$ distinct sizes, each at most $H$
and occurring at most $H$ times, have total weight at most $H^3$.
The two remaining tags distinguish the number $k=1$ or $k=H$ removed.
Let $R$ be what remains, so $ke\ge H$. Put $x=u+Cd<C^2$ and $t=i+Kx$.
Then $2t+3\le H\le ke$, giving $|R|+2t\le n$. Divide $t$ by $K$ to recover
$x,i$, then divide $x$ by $C$ to recover $d,u$. Recover the deleted size as
$e=(n+3-du-|R|)/k$. Reinserting its $k$ copies recovers $\mu$.

In both cases the output determines the input. Hence $Ks(n)\le4p(n)$
for $n\ge T$. Summing from $T+1$ through $N$ gives
$K S'(N)\le K S'(T)+4P(N)$. Each size has at least one partition, so
$P(N)\ge N+1$. Once $N\ge\max(T,KS'(T))$, the cumulative proportion
is at most $5/K$. Arbitrarily large $K$ therefore establish both limits.
[Lean proof](formal/SemigroupDensity.lean) · [Typeset appendix](proof.pdf#page=4)
