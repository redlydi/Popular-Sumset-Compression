# PROVEN • PSCC for every fixed δ > 16/17

Use ordered representations, S=Pδ(A), D=S−S, ε=1−δ and n=|A|≥1.
If |S|≤sqrt n use individual repairs. We may assume n sufficiently
large since taking A handles bounded n.

Write d(u)=|A minus (A+u)|. Half symmetric difference obeys the
triangle inequality and is invariant under all translations and
reflections. Each reflection x↦s−x with s in S moves A by at most
εn in that metric. Thus d(u)≤2jεn on jD, and

    |jD| ≤ n/(1−2jε) whenever 2jε<1,

by summing ordered difference counts. Also |S|≤n/δ.

### Sparse differences: |D| ≤ n/(log n)^4

This part needs only δ>2/3. Put t=ceil(sqrt(n)/log n). Choose any
T⊆S of size t. Independently sample ceil(3|D| log n/t) uniform points
of D. Each s has t partners s−T in D so the chance any s is missed
is at most |S| n^(−3)<1. Fix a successful set C of sample values.
Then |T|+|C|=O(sqrt(n)/log n). Fix s=t_s+c_s per sum.
For uniform a in A the pair t_s−a, c_s+a lies in A with probability
at least δ−2ε>0 by the union bound. Take Oδ(log n) independent
anchors and include all available T−a and C+a. A union bound over
S gives a successful realization of cost Oδ(sqrt n).

### Large differences: |D| > n/(log n)^4

Now |2D|/|D|=Oδ((log n)^4). By Tom Sanders, *On the Bogolyubov–Ruzsa
lemma*, [Theorem 1.1](https://arxiv.org/pdf/1011.0107), applied with
both inputs D in the integers, 2D−2D=4D contains a proper symmetric
progression Q of rank r=Oδ((log log n)^6) and size ≥n^(1−o(1)).
Indeed the log size loss is Oδ((log log n)^6 log log log n)=o(log n),
and a finite subgroup of the integers is trivial. Drop singleton axes.
Write Q in coordinates [−l_i,l_i] with integer generators g_i.

We need a rectangular tile V of volume M between n^(2/3)/2 and
n^(2/3), with each side a power of two and very short compared with
its corresponding Q side. Use coordinates [0,b_i−1], where b_i is
initially the largest power of two ≤1+l_i/(10r). Their product is
≥|Q|/(40r)^r=n^(1−o(1)) or larger, so halve sides until
M=2^floor((2/3)log₂ n). Every partial binary digit sum of V belongs
to Q. The coordinate map is injective on V by properness.

### Covering S without a rank factor

Give each possible origin z in S−Q an independent continuous uniform
priority. For s choose the highest priority origin in s−Q. This
places s in its chart z+Q with unique coordinates. Tile the entire
coordinate lattice by aligned boxes of sides b_i, and use every
origin-box pair selected by at least one s. Its image is a translate
of V; we allow overflow beyond Q.

For fixed z, at most

    ∏ ((2l_i+1+2(b_i−1))/b_i) ≤ exp(1) |Q|/M

boxes meet the coordinate box Q. Indeed the union on each axis
extends past the interval by at most b_i−1 sites at each end, zero
when b_i=1. Each relative inflation is at most 1+1/(10r).
For a fixed such box with at least
one candidate s in S, the intersection of all candidate sets s−Q
contains ≥|Q|/2 origins: in coordinates the span per axis is at most
b_i−1≤l_i/(10r), so intersection lengths are ≥2l_i+1−(b_i−1).
Their product is ≥|Q|/2 by the union bound on lost fractions.
Injectivity on one translated Q suffices for this lower bound, even
if the coordinate map has relations outside Q. All these common
origins belong to S−Q and include z. For z to win anywhere in this
box it must beat every other common origin. Probability ≤2/|Q|.
Thus the expected number of used pairs is ≤2 exp(1)|S−Q|/M.
Since S−Q lies in a translate of 5D, this is Oδ(n/M). Fix such
a realization. This avoids an exponential-in-rank rounding loss.

### Splitting and repairing

Index these tiles by i and denote their integer origins (including
the corner offset) by x_i. Assign every s to a tile containing it.
The log₂ M bits of V are independent index positions with weights
2^j g_i along the corresponding axes. Reserve

    m = 2 log₂ M − ceil(log₂ n)

bits for transfer between sides. Then H=2^m is between M²/(2n)
and M²/n and is ≥n^(1/4) for large n. Put all remaining bits on
the right, indexing their sums y_j. The two fixed list lengths are
Oδ(n/M) and M/H=O(n/M), hence Oδ(sqrt(n/H)).

For every regrouping of the reserved bits and every active pair X,Y,
we have Y in Q⊆4D and X=s−Y. With uniform a in A,

    Pr[Y+a ∈ A] ≥ 1−8ε,
    Pr[X−a ∈ A] ≥ 1−9ε.

The second inequality uses the distance from A to s−A followed by
translation by −Y. Thus the marginal sum exceeds one by at least
1−17ε>0. Apply [adaptive-grid.md](adaptive-grid.md). No points of
A outside the original set are inserted. This completes the proof.

The constant can be very large. There is no uniformity in δ at 16/17.
The logarithmic split in the proof is internal and the final cost is
Oδ(sqrt n).
