# Inputs, comparisons and novelty limits

The following sources are used at theorem or method level.

* [Reiher and Schoen, Note on the Theorem of Balog, Szemerédi, and
  Gowers](https://arxiv.org/abs/2308.10245). With energy ≥|R|³/K
  and loss parameter 1/4 (weakening 3/4 to 1/2) we use ≥|R|/(2√K) and difference growth
  O(K^4). This gives the explicit exponents in interval-reduction.md.
  The majority result needs only polynomial dependence.
* [Petridis, New Proofs of Plünnecke-type Estimates](https://arxiv.org/abs/1101.3507).
  We use the classical abelian implication |X+Y|≤K|X| ⇒
  |aY−bY|≤K^(a+b)|X| for nonnegative integers a,b. In particular
  X=−Y converts small difference growth to bounds for signed sums.
  Ruzsa triangle follows by fixing a representation of each x−z
  and mapping (x−z,y) to (x−y,y−z). Covering follows by taking a
  maximal disjoint family of translates.
* [Croot and Sisask, A probabilistic technique for finding almost-periods
  of convolutions](https://arxiv.org/abs/1003.2978). We use the
  sampling idea. The needed simultaneous Hilbert-space argument with
  signed residuals is given directly in majority-minimax.md.
* [Sanders, On the Bogolyubov–Ruzsa lemma, Theorem 1.1](https://arxiv.org/pdf/1011.0107).
  In the discrete abelian case with both inputs T this gives a proper
  symmetric coset progression in 2T−2T of dimension O(log^6(2K))
  and log volume loss O(log^6(2K) log log(2K)) at large K.
  Here K is at most a fixed power of log n. The subgroup is trivial
  in the integers. No claim about the optimal dimension is needed.
* The minimax step can also be proved by separation: the capped
  simplex has finitely many vertices (uniform m-subsets). Map
  each mixed action to its payoff vector against those vertices.
  If that compact convex image misses the closed orthant of vectors
  ≥σ, strict separation gives a nonnegative separating normal
  (the orthant is upward closed). Normalize the normal to sum one.
  The resulting mixture of vertices contradicts section 3.

## UNKNOWN • Priority

Web queries for popular sumset compression and covering by small subsets
were supplemented by Undermind title retrieval (including Lev's
Additive Bases in Abelian Groups and Nathanson's Thin bases in additive
number theory) and Firecrawl paper search (including Croot–Sisask and
Locality in Sumsets). Title retrieval is not evidence that the full
papers exclude or contain this result. The searches did not establish
priority or the status of PSCC in the literature. Neither a cardinality
lower bound on a sumset nor a theorem allowing unrestricted summands
immediately gives the internal prescribed-target theorem proved here.
