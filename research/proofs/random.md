# PROVEN • Dense random sets admit thin internal covers

Fix 0<p≤1 and 0<η<1. With probability tending to one a Bernoulli-p
subset A of {0,...,N−1} contains B of size O_{p,η}(√N) whose sumset
contains EVERY integer in [ηN,(2−η)N]. The same holds for a uniform
floor(pN)-subset. In particular these models satisfy PSCC with high
probability for every fixed δ: take η=pδ/4 since |A|≥pN/2 with high
probability and the ambient count is ≤ηN+1 outside the interval.

## Construction

Use two independent Bernoulli layers X,Y of intensity ρ=p/3. Their
union has intensity less than p and can be coupled inside A by adding
independent points with suitable probability. For the fixed-size model,
if the union fits, extend uniformly to the prescribed size, otherwise
draw a fresh uniform set. Exchangeability gives the desired marginal,
and overflow has probability o(1) by concentration.

Let c=1/(4 log(1/ρ)), L=floor(c log N), h=floor(L/4),
m=ceil(√N L), where the product is L times the square root of N.
Work for N sufficiently large. Choose a fixed integer r with
r c log(1/(1−ρ))>3. Every integer window of m consecutive sites in
the ambient interval contains an X-run of length L with high probability
simultaneously: use floor(m/L) disjoint trials per window with success
probability ρ^L≥N^(−1/4) and union bound over N windows.

For each real v in [η,2−η] the interval (0,1) ∩ (v−1,v)
has length ≥η. Choose r distinct interior values β_j there. On a
neighborhood of v, both β_j and v'−β_j stay a positive distance
from 0 and 1. Compactness gives a finite list of such neighborhoods
and associated tuples covering the target range, with uniform positive
margin and within-tuple separation (trivial for r=1).

Partition target integers into chunks of length m, possibly shorter
at the end. For chunk start s choose a tuple for s/N and set
y_j=floor(Nβ_j). For each j take one full X-run starting at x_j
inside [s−y_j,s−y_j+m−1], using X alone. All these windows fit by
the margin. Keep all run elements. For each distinct tuple and j
partition [y_j−3m,y_j+3m] from the left into full cells of length h,
discarding the last fragment. Keep one point of Y in every occupied
cell. These latter choices are shared across chunks.

For each target t in this chunk the partner interval
[t−x_j−L+1,t−x_j] lies within [y_j−2m,y_j+2m] and contains at least
three full cells, in fact their total length is at least L−2h≥L/2.
For fixed t these intervals are disjoint across j by separation.
Conditioned on X the probability all full cells for t fail is thus
≤(1−ρ)^(rL/2)=o(1/N). Union bound over ≤2N targets proves coverage.
The cost is at most r(2N/m+1)L plus O_{p,η}(m/h), hence O_{p,η}(√N).

## Scope

The proof also works under stochastic domination of these layers.
It uses only the window event for X and the absence of simultaneous
empty aligned cells for Y. A deterministic dense set can fail the first
event even at density 1/2 (even integers). Dilation fixes that example
but does not prove a general structural lemma. No random-set threshold
for independent sampling of B is being asserted.
