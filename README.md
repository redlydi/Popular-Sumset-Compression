# Popular Sumset Compression Conjecture (PSCC)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25315743.svg)](https://doi.org/10.5281/zenodo.25315743)

**Status: the two main theorem statements are proved in Lean 4; preprint for independent review.** Both the original fixed-threshold conjecture and the stronger uniform bound hold for every $0<\delta<1$. The upper bound no longer has a $\sqrt{\log n}$ factor.

**Posted by:** Ivan Blondin (redlydi), 29 November 2026. The [original Zenodo note](https://doi.org/10.5281/zenodo.24658224) records the conjecture as first posed. The question, proof development, manuscript and Lean implementation involved substantial AI assistance. This result is formally verified; independent peer review and bibliographic priority are not claimed.

- **[Read the complete preprint (PDF)](PSCC-proof-v2.0.0.pdf)** · [LaTeX source](research/proofs/pscc-III.tex)
- [Fixed-threshold Lean theorem](https://github.com/redlydi/Popular-Sumset-Compression/blob/8c28d742fd3770d9b394d08f1d2760623fcce451/formal/PSCCFixedProof.lean) · [Uniform Lean theorem](https://github.com/redlydi/Popular-Sumset-Compression/blob/8c28d742fd3770d9b394d08f1d2760623fcce451/formal/PSCCUniformProof.lean)
- [Formal verification notes](https://github.com/redlydi/Popular-Sumset-Compression/blob/8c28d742fd3770d9b394d08f1d2760623fcce451/formal/PROGRESS.md) · [Passing Lean CI #46](https://github.com/redlydi/Popular-Sumset-Compression/actions/runs/49924695741)

## Statement

Let $A\subseteq\mathbb Z$ be finite, with $|A|=n\ge1$. Define the ordered representation count and popular sumset by

$$
r_A(s)=|\{(a,b)\in A^2:a+b=s\}|,\qquad
P_\delta(A)=\{s:r_A(s)\ge\delta n\}.
$$

**Theorem (original PSCC).** For every fixed $0<\delta<1$, there exists $C_\delta>0$ such that every such $A$ admits $B\subseteq A$ with

$$
|B|\le C_\delta\sqrt n,\qquad P_\delta(A)\subseteq B+B.
$$

**Uniform strengthening.** A single absolute constant $C>0$ works with $C_\delta = C\delta^{-5}$ for all $0<\delta<1$. Both Lean proofs are checked without `sorry` or additional axioms.

## Elementary bounds before the proof

Define

$$
f_\delta(n)=\max_{A\subseteq\mathbb Z,\ |A|=n}\min_{B\subseteq A,\ P_\delta(A)\subseteq B+B}|B|.
$$

For fixed $\delta\in(0,1)$, elementary arguments give

$$
c_\delta\sqrt n\le f_\delta(n)\le C'_\delta\sqrt{n\log n}
$$

for $n\ge2$.

**Lower bound.** For $A=\{1,\ldots,n\}$, there are $2n-2\lceil\delta n\rceil+1$ popular sums. Since $|B+B|\le |B|(|B|+1)/2$, the claimed lower bound follows (adjusting the constant for finitely many small cases).

**Upper bound.** There are at most $n/\delta$ popular sums because the total representation count is $n^2$. Each popular sum has at least $(\delta n-1)/2$ disjoint unordered representations with distinct endpoints. Sample each element independently with probability $q=\sqrt{12\log n/(\delta n)}$ for sufficiently large $n$. The probability of missing any particular popular sum is at most $\exp(-q^2(\delta n-1)/2)\le n^{-3}$ for $\delta n\ge2$. A union bound gives failure probability at most $1/(\delta n^2)$, and Markov's inequality gives probability at most $1/2$ that the sample size exceeds $2nq$. Thus a suitable sample exists for sufficiently large $n$; smaller cases are absorbed into the constant.

The formalized theorem removes the logarithmic factor. Together with the interval example, it gives $f_\delta(n)=\Theta_\delta(\sqrt n)$ for each fixed $\delta$.

## Discussion

References to prior results, proofs and counterexamples are welcome via [Issues](https://github.com/redlydi/Popular-Sumset-Compression/issues).

This repository records the original question, the written argument, and its Lean formalization.

## Citation

Blondin, I. (2026). *Internal Bases for Popular Sums: A Proof by Common Patterns on a Binary Tree*. AI-assisted preprint, version 2.0.0. Zenodo. https://doi.org/10.5281/zenodo.25315743. [PDF](PSCC-proof-v2.0.0.pdf).

Historical versions in the same Zenodo chain:

- Version 1.2.1: https://doi.org/10.5281/zenodo.24737562.
- Original question note, version 1.2.0: Blondin, I. (2026). *On the Compression of Popular Sumsets*. https://doi.org/10.5281/zenodo.24658224 (not the proof).
- Concept DOI for all versions: https://doi.org/10.5281/zenodo.24657666.

The original PDF and `conjecture.tex` are preserved as historical materials; they are not the current manuscript. To rebuild the new PDF, run `latexmk -pdf -interaction=nonstopmode -halt-on-error -file-line-error pscc-III.tex` from `research/proofs/` (TeX Live with LaTeX base, recommended and extra packages).
