# REFUTED • Universal use of the transferable grid criterion

Fix 0<δ<1/2. There exist sets A with Ωδ(n) popular sums for which
grids from [adaptive-grid.md](../proofs/adaptive-grid.md) of combined
index volume O(n) can account for only o(n) distinct popular sums.
Here every grid has m≥c log₂ n transferable bits for a fixed c>0
and the marginal condition for every split, even with no uniform
positive slack (p+q≥1 suffices). We allow arbitrary integer weights,
inactive descriptions, different distributions for different splits
and collisions. This rules out this particular universal criterion,
not PSCC. In fact these sets can satisfy PSCC.

## Random set and uniformity

Choose δ<ρ<1/2 and sample A in [0,N−1] independently at density ρ.
With high probability n=(ρ+o(1))N and an interval of Ωδ,ρ(N)
central sums is popular: take ambient representation counts ≥λN,
δ/ρ<λ<1. Expected counts are ≥ρ²λN, and changing one indicator
changes the count by at most two, so bounded differences and a union
bound suffice. These are also sets to which the random interior
theorem from the first session applies.

Fix τ>0 with ρ+2τ<1/2. Let b=ceil(3 log₂ log N), L=2^b.
With high probability the following holds simultaneously for all
b-bit affine cubes with weights of absolute value ≤N and arbitrary
integer offset. If at least (1−τ)L values are distinct, the fraction
of indices landing in A is ≤ρ+2τ. Indeed, ignore duplicates at a
cost ≤τL. On distinct values the upper tail above ρL+τL is at most
exp(−2τ²L) by Hoeffding, counting outside points as always absent.
The number of relevant cubes is ≤(2N+1)^b (2bN+N+1), since only
offsets between −bN and (b+1)N can meet the ambient interval.
The union bound tends to zero. This statement includes every
translate and therefore every average over translates, even if
the distribution is chosen after seeing A.

## Why inactive indices do not rescue the grid

Prove uniformly that the ratio of distinct active target values in
[0,2N−2] to grid volume IJ2^m tends to zero. Suppose it is ≥α>0.
Then a fraction ≥α of all index tuples are active and in this range.
There are O_α(1) weights of magnitude >N. To see this, complement
negative bits, fix all other coordinates and order these large bits
by inclusion of subsets. A chain contains at most two subsets with
sums in the range, since two strict steps add more than 2N. A random
maximal chain through h such bits therefore gives at most
2 binom(h,floor(h/2)) admissible subsets by summing their chain
probabilities. The fraction is O(1/sqrt h), proving the claim.

Partition the remaining bits into consecutive blocks of b (discard
a short remainder). All but O_{α,τ}(1) blocks have at least (1−τ)L
distinct values, since the total distinct count is at most the grid
volume times the product of the within-block distinct fractions.
Reorder the good blocks together. Their number k tends to infinity.
At each cut between successive good blocks consider the split with
the prefix on the left and suffix on the right, putting other bits
on the left. At least one side has required marginal ≥1/2. Select
a common side occurring at ≥(k−1)/2 cuts.

For the left side, reveal i,j and other bits first, then the good
blocks from left to right under the uniform product measure on all
indices. At a selected cut, conditioning on the prefix up to but
excluding its last block, the mean of the anchor success probability
over that block is ≤ρ+2τ by uniformity. Thus a fraction ≤2(ρ+2τ)<1
can have marginal ≥1/2. This necessary event for activity depends
only on the revealed prefix and the fixed law for the cut. Multiply
the conditional bounds successively. For the right side reveal in
reverse order, using the first suffix block instead. In either case
the active fraction is at most [2(ρ+2τ)]^((k−1)/2)=o(1),
a contradiction. The bound is uniform for each α, so summing over
any family of combined volume O(n) proves the assertion.

Only the universal transfer criterion is excluded. In particular
this argument does not address grids requiring the condition at
only a few cuts, nor covers built by other selection rules.

## Endpoint extension: δ=1/2 with any fixed positive slack

The same obstruction holds at equality if the grid needs p+q≥1+γ
for fixed γ>0, as required in the positive theorem. Take Bernoulli
density ρ_N=1/2+1/log N. With high probability |P_{1/2}|≫N/log N:
sums with ambient count ≥N(1−1/log N) have expected multiplicity
above ρ_N N/2 by Ω(N/log N), exceeding simultaneous concentration
errors O(N^(2/3)). Also these examples still admit thin covers by
the random interior theorem: couple a fixed density 1/3 subset
inside A and use the fact that any popular sum stays away from
both endpoints by a fixed fraction of N.

We need a uniform version of the cube bound allowing arbitrarily
large weights, since the candidate active fraction is now vanishing.
For each affine cube, choose an affine basis of those indices in
{0,1}^b mapping into [0,N−1]. It has at most b+1 members. Their
indices and integer images determine the affine function on their
affine span. Every index outside that span misses the interval by
definition. Thus there are at most 1+Σ_{j=1}^{b+1}(LN)^j relevant
partial maps (ignoring all values outside the interval). One need
only test partial maps having at least (1−τ)L distinct values
when counting also the omitted points as individually distinct.
For those, duplicates inside cost ≤τL. The same exponential
tail and union bound apply because log of this count is o(L).

Take τ>0 sufficiently small that ρ_N+2τ<(1+γ)/2 with a uniform
gap eventually. Partition ALL bits into b-blocks. If the distinct
active ratio is ≥1/(log N)^2, at most O_τ(log log N) blocks have
distinct fraction below 1−τ, by the product bound. At each cut
use the side whose marginal is ≥(1+γ)/2. The conditional survival
factor is now ≤2(ρ_N+2τ)/(1+γ)<1 uniformly. Thus the active ratio
is ≤exp(−Ω_{c,γ}(log N/log log N)), a contradiction.
The total distinct coverage at volume O(n) is O(n/(log N)^2),
insufficient even up to O(sqrt n) individual repairs.

The improvement over the fixed-density obstruction is precisely
the endpoint with fixed slack. This does not exclude other adaptive
algorithms with a different criterion.
