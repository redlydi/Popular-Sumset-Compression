# Popular Sumset Compression Conjecture (PSCC)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24657667.svg)](https://doi.org/10.5281/zenodo.24657667)

A proposed problem in additive combinatorics.

**Posted by:** Ivan Blondin (redlydi)  
**Date:** 29 November 2026  
**Status:** Proposed conjecture; novelty and open status have not been independently established.  
The formulation and exposition were developed with AI assistance.

## Statement

Let $A\subseteq\mathbb Z$ be finite, with $|A|=n\ge1$. Define the ordered representation count and popular sumset by

$$
r_A(s)=|\{(a,b)\in A^2:a+b=s\}|,\qquad
P_\delta(A)=\{s:r_A(s)\ge\delta n\}.
$$

**Conjecture.** For every fixed $0<\delta<1$, there exists $C_\delta>0$ such that every such $A$ admits $B\subseteq A$ with

$$
|B|\le C_\delta\sqrt n,\qquad P_\delta(A)\subseteq B+B.
$$

## Elementary bounds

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

The question is whether the logarithmic factor can be removed.

## Discussion

References to prior results, proofs and counterexamples are welcome via [Issues](https://github.com/redlydi/Popular-Sumset-Compression/issues).

This repository records and disseminates the question rather than claiming a solution or established priority.

## Citation

Blondin, I. (2026). *On the Compression of Popular Sumsets*. Zenodo. https://doi.org/10.5281/zenodo.24657667
