# PROVEN • Adaptive covers on an indexed sum grid

Let A be a nonempty finite set of n integers. Suppose each required sum
has a chosen description

    x_i + y_j + sum_{b in F} v_b,      F ⊆ {1,...,m},

where i and j index two lists of lengths I and J (repetitions allowed).
Call H=2^m. Suppose I,J ≤ C sqrt(n/H) and H≥n^c for fixed c>0.
For any split of the bits into a left and right list, let X and Y be
the resulting partial sums, including x_i and y_j respectively. Only
indices participating in at least one required description matter.

Assume that for each split there is a distribution on integer anchors a
and real numbers p,q in [0,1] with p+q≥1+γ, for fixed γ>0, such that

    Pr[X−a ∈ A] ≥ p,   Pr[Y+a ∈ A] ≥ q

for each participating left and right index respectively. Then a subset
of A of size O_{C,c,γ}(sqrt n) covers all required sums. The two events
at the same anchor need not be independent.

## Proof

A node stores two lists of indices of lengths L,R and any subset of the
descriptions they encode. One trial inserts every available X−a and Y+a
into B, costing at most L+R. After h independent trials call an index
bad if its success frequency is below its marginal lower bound minus γ/3.
Two nonbad indices have successes in common, so every still uncovered
description touches a bad index. Hoeffding bounds each bad probability
by exp(−2hγ²/9). By expectation of the sum of the two bad fractions,
some realization has EACH fraction ≤2 exp(−2hγ²/9); empty nodes need
no trials. Partition the survivors according to a bad side, breaking
ties arbitrarily. This makes at most two children.

Here are explicit budgets to ensure that rebalancing does not cost
a growing factor. At depth d put k=4d and maintain both list sizes
≤2C sqrt(n) 2^(−k) and the number of bits on each side within k+1
of m/2. Start at the nearest half split. If k+4>m/2−1, finish this
node directly as below. Otherwise choose h=O_γ(k+1) large enough for
the preceding bad fraction bound to be ≤2^(−(2k+12)).

In the bad-left child, shift bits from right to left until the right
has floor(m/2)−(k+4) bits. This moves at most 2k+6 bits. Keep the
indices of surviving descriptions, projecting the right indices onto
the retained coordinates. The new right list is bounded by the FULL
index count J·2^(floor(m/2)−k−4) ≤ C sqrt(n) 2^(−k−4).
The new left list is bounded by the old left size times the bad fraction
times 2^(2k+6), so it too meets the next budget. The bit counts meet
the new imbalance limit. Interchange left and right in the other child.
The change is a regrouping of the very same summands, with no carry or
independence assumption on the digits. Pruning never creates new required
descriptions.

At terminal depth, each active description succeeds in a single trial
with probability at least γ by inclusion-exclusion. O_{C,γ}(log(2n))
trials suffice by a union bound over at most IJH≤C²n descriptions.
There are at most 2^d nodes per depth. Nonterminal cost divided by
sqrt(n) is bounded by a constant times Σ(d+1)2^(−3d). At terminal
depth d>m/8−5/4 the corresponding bound is O(2^(−3d) log(2n)),
bounded since m≥c log₂ n. This proves the claim.

## Limits

The hypothesis is on both marginals with the same distribution.
A positive probability of joint success alone does not give it. In
particular, applying the construction with independent trials without
the bad-index partition would leave a logarithmic cost.
