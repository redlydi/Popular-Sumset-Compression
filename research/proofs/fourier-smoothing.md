# PROVEN • Smoothing at precision e=(log log n)/(log n)^(1/4)

This strengthens the tolerance in [endpoint-smoothing.md](endpoint-smoothing.md).
Put L=log n and e=(log L) L^(−1/4). Use the same localization,
notation and cheap exceptional graph argument as in that proof. Thus
D=U−U has size ≥n/L^8, |2D|≤n L^b and B=4b+40. We replace the
common period construction. All limits below are as n→∞ at fixed b.

## A slowly varying reference measure

Apply [Sanders, Theorem 1.1](https://arxiv.org/pdf/1011.0107) to
D,D. Obtain Q₀⊆2D−2D proper symmetric, rank r=O_b((log L)^6),
size ≥n exp(−O_b((log L)^7)). Write Q₀ in integer coordinates
|m_i|≤l_i with l_i≥1 and map φ(m)=Σ g_i m_i.
Let J_i be independent two-sided geometric variables with mass
proportional to exp(−10(r+1)|j|/l_i) on the integers. With probability
≥1/2 the vector J is in the box: each tail is at most 2exp(−10(r+1)).
Let μ be the law of a uniform element of D+Q₀ plus φ(J), independently.
Then

    μ(d) ≥ 1/(2|D+Q₀|)  (d∈D),
    μ(x+y) ≤ exp(10(r+1) Σ |m_i|/l_i) μ(x)   (y=φ(m)).

The second inequality follows by shifting the geometric variables
before projection, and holds also for −y. By Plünnecke–Ruzsa
|D+Q₀|≤|5D|≤n L^O_b(1) since D is symmetric.

## A relative spectrum calculation

Let W⊆D have size ≥n/(2L^B), ρ its uniform probability.
Then ρ≤L^O_b(1) μ. For L^(−1)≤t≤1 call a frequency α∈ℝ/ℤ
large if |E_ρ χ_α|≥t, where χ_α(x)=exp(2πiαx).

There is a list Λ of O_b(t^(−2) log L) large frequencies such
that every y=φ(m) with

    |m_i|≤l_i L^(−20),    ||α y||_{ℝ/ℤ}≤L^(−20)  (α∈Λ)

satisfies |1−χ_β(y)|≤L^(−5) for EVERY large frequency β.

Here is a direct proof based on relative dissociation. Start with
an empty list. Maintain the bound 1+j/L^4 on the μ-integral of
every product P of factors 1+Re(ω_α χ_α), |ω_α|≤1, over j listed
frequencies. Adjoin any large frequency keeping the next bound
until no further one is possible. At j≤L³ choose phases making
the ρ-mean real parts equal to |E_ρ χ_α| and use modulus t/2.
By log(1+x)≥x−x² for |x|≤1/2,

    jt²/4 ≤ E_ρ log P ≤ log E_ρ P ≤ O_b(log L).

Hence the process stops before L³ and has the claimed length.
For any unlisted large β maximality gives a product P on the list
with |∫ χ_β P dμ|>L^(−4) by expanding the extra factor.
For y as stated, μ shifted by y differs in relative mass by
O((r+1)² L^(−20)). Also ∫|P(x+y)−P(x)| dμ(x)
is O(j L^(−20)): telescope, bounding each changed factor by
2π L^(−20) and integrating the product of the other nonnegative
factors with the changed phases and the omitted coefficient zero.
Comparing ∫χ_β P with its translate gives

    |1−χ_β(y)| L^(−4) ≤ O(((r+1)²+j)L^(−20)).

This proves the assertion, including listed frequencies directly.
No cardinality bound on the unlisted spectrum is required.

## Peeling spectral mass

Use normalized Haar measure on the circle, u=1_A, and let
dσ=|û|² dα/n be a probability. Initially keep all frequencies as
the residual. Its measure σ' is the restriction of σ to the
remaining symmetric set. Put κ=e²/1000. While more than n/L^B
differences d∈D satisfy |∫χ_α(d)dσ'(α)|>κ, take a same-sign
set W of at least n/(2L^B) of them (the coefficients are real).
Then ∫ |E_{d∈W} χ_α(d)| dσ'(α)>κ.
For some
t in [κ/2,1] the residual mass at level t is at least κ²/(8t²).
Otherwise integrating the tail over [0,κ/2] and [κ/2,1] gives
at most κ/2 + κ/4, impossible. Record its list from the
previous section and remove its entire spectrum at level t,
which is symmetric.

Masses removed are disjoint, so the procedure terminates and the
sum of 1/t² over steps is at most 8/κ². The combined list length is

    k ≤ O_b(log L Σ t^(−2)) ≤ O_b(κ^(−2) log L)
      = O_b(L/(log L)^3).

Split u=f+r₀ by Fourier restriction to removed and remaining
frequencies. Both are real square-summable functions. By Parseval
||r₀||₂≤√n, and its translate correlations are bounded by κn
on D off a symmetric E of size ≤n/L^B. Every y obeying all recorded
constraints and the coordinate bounds has ||τ_y f−f||₂≤L^(−5)√n.

## Realizing the constraints in the integers

Use the determinant-one lattice in dimension d=r+k of vectors

    (m, (α_j φ(m)−z_j)_{j≤k}),    m∈ℤ^r, z∈ℤ^k,

choosing real representatives for the frequencies. Let K be the
symmetric box with half-widths l_i L^(−20) in the first coordinates
and L^(−20) in the others. Then

    vol(K) ≥ |Q₀| (2/3)^r L^(−20d) ≥ n exp(−o(L)).

For successive minima λ_i, Minkowski's second theorem gives
∏ λ_i ≤ 2^d/vol(K). Take independent lattice vectors in λ_i K
and integer coefficients of magnitude ≤floor(1/(dλ_i)).
Their sums lie in K and number at least

    ∏ 1/(dλ_i) ≥ vol(K)/(2d)^d ≥ n exp(−o(L)).

The projection to φ(m) is injective there: properness on Q₀
recovers m and the last widths <1/2 force each z_j. This gives
a proper symmetric progression Q₁ of rank ≤d with all the required
constraints.

Take P uniform averaging on Q₁. Shrink the half-lengths as in
endpoint-smoothing.md by the factor e²/(10 max(1,d)) and round
down, obtaining Q. The loss is exp(O(d log L))=exp(o(L)).
The residual testing argument in that file applies unchanged,
since ||(I−P)f||₂≤L^(−5)√n, and 1/(e²/16−κ)≤L eventually.
Thus properties 1–3 there hold for the new e, and the rank of Q
times log L is o(L).

The only passage through Sanders' theorem is BEFORE the varying
accuracy spectrum argument. Applying it with the final spectral
complexity instead would not justify these exponents.
