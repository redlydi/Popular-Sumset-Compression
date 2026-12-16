# REFUTED • Efficient threshold raising through internal components

Fix **any** 0<δ<θ<1. For arbitrarily large N there is A⊆[0,N−1],
n=|A|=Θ(N), with |Pδ(A)|=Ω(n), such that every nonempty C⊆A obeys

    |Pθ(C)| ≤ min(|C|/θ, K N log N / |C|).

Here K depends only on δ,θ. Consequently even a fractional cover of all
but O(√n) requested sums by the families Pθ(C) has

    Σ_C w_C √|C| = Ω_{δ,θ}(n^(3/4)/(log n)^(1/4)).

Weights are nonnegative and total weight on each covered target is at
least one. The same lower bound holds for overlapping, adaptively
chosen components. Thus no fixed multiplicative decrease in threshold
can be obtained for free by that black-box cost rule. This is NOT a
refutation of PSCC or of the logical implication between two PSCC
statements. It does not bound the cost of the union of interacting
witnesses from below.

## Proof

Choose fixed p strictly between δ and θ. Take independent Bernoulli-p
points on the interval I. With probability tending to one n=pN+o(N).
Also |Pδ|≫N: for λ strictly between δ/p and 1 every s with at least
λN ambient ordered pairs has expected multiplicity ≥p²λN.
Changing one bit changes a count by at most two, so bounded differences
and a union bound give simultaneous deviations ≤N^(2/3) with high
probability. The triangular ambient counts give linearly many such s.

Embed I in the cyclic group of order 2N. All original sums retain
distinct residues. Put f=1_A−p1_I and use unnormalized Fourier
coefficients. With high probability max |f̂| ≤ 4√(N log N): apply
Hoeffding to real and imaginary parts at each frequency and union
bound. Fix both events, simultaneously for all components.

Let b=|C|, F=Pθ(C). For s in F,

    (1_C * f)(s) ≥ r_C(s) − pb ≥ (θ−p)b.

Parseval for the counting norm gives

    (θ−p)² b² |F| ≤ ||1_C*f||₂² ≤ b max |f̂|².

The other bound follows by total pair count. In fact the Fourier bound
still holds for targets requiring ≥θ b partners of C anywhere in A.
For ordinary internal components the two bounds imply

    |F|/√b ≤ min(√b/θ, K N log N / b^(3/2))
            ≤ O_{δ,θ}((N log N)^(1/4)),

by splitting at b=√(N log N). Sum against w_C and use the coverage
constraints. The constant fractional dual weight reciprocal to this
last bound certifies the cost. For cross components C,D⊆A with
threshold θ max(|C|,|D|), use the larger set as C. The same proof
applies because the trivial count is ≤min(|C|,|D|)/θ.

## Why this need not make A difficult for PSCC

The first-session [random interior theorem](../proofs/random.md)
holds with high probability in this same model. The two events
intersect. There is therefore a direct cover of cost Oδ,θ(√n)
even while the internal component budget diverges relative to √n.
The example includes δ=1/2 and every fixed θ>1/2. When θ approaches
δ with n the constants in the proof are not uniform.
