# Audit of the strict-majority argument at 732488cb

This is an internal mathematical check. It includes a shorter alternative
route below and does not certify external inputs or establish priority.
All set sizes n are positive and pairs are ordered.

## What breaks at half

* In [majority-structure](../proofs/majority-structure.md) the two
  partner sets have intersection at least (2δ−1)n. This is used also
  in the exceptional-row repair of [majority-minimax](../proofs/majority-minimax.md).
  The lower bound can vanish. For A={0,1,10,11} take 1 and 21.
* The same structural file uses δ−2ξ>1/2 for intersection of the
  weighted index sets. The choice ξ=(δ−1/2)/4 must itself be positive
  for the residual degree argument. Sections 1–3 of
  [interval-reduction](../proofs/interval-reduction.md) replace both
  steps by good edges and a bounded packing of pivots. To keep the
  original threshold use the pivots BEFORE shrinking A.
* The remaining analytic use is Σ h(g)(u+g−1) ≥ (2δ−1)n.
  At half this gives neither a positive normalization bound nor
  slack. The algebra is sharp at g=1/2 for either value of u:
  on [0,2/3] the two gaps are 0 and (2g−1)²/(2(1−g)),
  on [2/3,1] they are 3g/2−1 and (1−g)/2. A piecewise Wolfram
  Reduce check returned False for a violation on each closed interval.
  The cap includes g=1 separately. The
  [grid obstruction](../counterexamples/grid-barrier.md) rules out
  simply finding fixed slack by another law on all splits at half.

## Checks of the original proof

In the small-family rule t²≥n L^(1−b), so |E|L/t≤t.
The L rounds for the residual fit b=7, and the L^(2a) possible
intersection deletions fit b=4a+10. Use the original intersections
throughout. A surviving pivot belongs to all the relevant S_i,
so every H used in the triangle bound has the required size.

The energy drop uses the pre-update residual. The common output in
the sampling step determines at most one tuple for each shift.
Differences of two shifts cost 2e per average and their sums 4e.
The small autocorrelation estimate is only needed on U−U. For the
capped distribution the exceptional mass contributes ≤κn to the
squared norm and the rest ≤κn. The Lipschitz bound gives translation
error ≤(9/2)z/(2σ√n) after normalization. Compactness holds because
the support U−A is finite. The game guarantees fewer than m payoffs
strictly below σ, by testing their uniform m-subsets. In the row
repair mπ_t≤1 and distinct t give distinct s−t. The two list sizes
are O(m) and O(1+|E|L/m), so paying L for anchors fits the budget.

In [linear-density](../proofs/linear-density.md) only the chart and
split are needed. The overflow in a coordinate is at most b_i−1
on each side, including zero for b_i=1. The intersection for one box
is inside a translate of the proper progression. No injectivity on
a dilate is needed. The number of winning boxes is bounded in
expectation even if wins at different boxes are dependent.
In [adaptive-grid](../proofs/adaptive-grid.md) the two frequency
lower bounds sum to at least 1+γ/3 on good indices. A move multiplies
the bad side by at most 2^(2k+6) after a reduction of 2^(−2k−12).
The other side is bounded by the full projected list. The depth
sum Σ(d+1)2^(−3d)=64/49. The terminal logarithm fits because m
there denotes a positive fraction of log₂ n. No gap found in this
route for fixed δ>1/2.

## A second proof avoiding the game

Use [endpoint smoothing](../proofs/endpoint-smoothing.md) at the
original fixed δ. Discard its property 3 exceptions in each of the
boundedly many groups. Put u=1_A, v=Pu and ν=Pv/n. Then for each
remaining s, by self-adjointness, reflection symmetry and Cauchy–Schwarz,

    ν(A)=||v||²/n ≥ ⟨v,R_s v⟩/n = ν(s−A) ≥ δ−e.

Each translation by y∈Q costs ≤e on any n-point event by property 1
and contraction. Thus both separate marginal lower bounds are δ−2e.
For large n their sum is at least 1+(δ−1/2). Also |V−Q|≤n/(δ−2e)
by summing ν(x−A) over x for the surviving targets V.
The same chart and repair proofs apply. This isolates the remaining
strict inequality in the last step. At δ=1/2 the estimates alone
give 1−4e and do not close the problem.
