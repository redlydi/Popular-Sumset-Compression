# PSCC investigation • 16 December 2026

**UNKNOWN.** The universal Oδ(√n) bound and its negation are unresolved here.
Throughout n≥1, A is a set of n integers, r counts ordered pairs including
loops, Pδ={s:r(s)≥δn}, and fδ(n) maximizes over A the minimum size of
B⊆A with Pδ⊆B+B.

## Dependencies and interpretation

1. Baseline: the interval count gives 2√(1−δ) and the paper's independent
   selection gives 2/√δ as coefficients of √n and √(n log n) respectively.
   [Bounds](../proofs/bounds.md) replaces them by K times the optimized
   density coefficient and 1/√δ. At δ=1/4 the lower coefficient rises from
   √3 to approximately 2.0310. Wolfram independently evaluated the elementary
   density comparison at δ=1/10,1/4,1/2. K comes from Python and the proof.
2. The same dense interval models give lower examples yet admit the right
   order by [two independent layers](../proofs/random.md). This rules out
   divergence with high probability in that model, not rare realizations.
3. [Digits](../proofs/digits.md) uses small total normalized displacement
   to offset the cost of splitting exceptional coordinates. [Carries](../counterexamples/carries.md)
   explains why arbitrary projections are different.
4. [Reflections](../proofs/reflections.md) recovers the sublinear regime.
   The linear problem requires additional control of anchors. The
   [graph lower bound](../counterexamples/graph.md) rules out an argument
   based solely on disjointness and color sizes.
5. [Outstanding issues](../open-problems/bridge.md) and [source notes](../literature/sources.md).

## Reproducibility

Run python3 research/experiments/check.py and compare stdout to results.json.
All subsets of {0,...,10} containing zero are included. For each B, one
plus the largest missed multiplicity is exactly the first threshold it
covers. Enumeration by increasing size gives minima. half_worst lists
the largest minimum for threshold ceil(n/2) and one witness by n in this
finite universe. Example: n=8, {0,1,2,3,4,5,9,10} needs six. The separate
dynamic program takes maxima of products over signed digits, with columns
n, total count and largest lift. No extrapolation or Lean check is claimed.
SageMath was unavailable.
