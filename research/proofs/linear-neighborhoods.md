# Localization with two linear-size neighborhoods

Fix 0<δ<1, n=|A|≥1, A⊂ℤ finite. Outside targets coverable at cost
Oδ(√n), divide Pδ(A) into Oδ(1) families S. For each nonempty S
there are C⊆A and finite Q,W⊂ℤ with the following properties.
Here K≥1 and η>0 depend only on δ. The statements apply for all
sufficiently large n in terms of δ.

    r_{C,A}(s) = |C ∩ (s−A)| ≥ ηn     (s∈S)
    |C−Q| ≤ Kn,      |S−Q| ≤ Kn
    |Q|, |W| ≥ n^0.99,       |Q+W| ≤ 2|Q|.

The important point is the simultaneous linear bounds, even if the
ambient difference set has superlinear size.

## Proof

Apply [endpoint smoothing](endpoint-smoothing.md) at δ itself.
Write u=1_A, v=Pu, h=P²u, e=(log n)^(−1/40). Work in one group.
The averaging is symmetric. We have 0≤h≤1, Σh=n and, for y∈Q,

    ||τ_y h−h||₂ ≤ e√n,      ||τ_y h−h||∞ ≤ e².

The first estimate is contraction. For the second, the proof of that
lemma constructs Q by shrinking the progression Q₀ supporting P so
that |Q₀ △ (Q₀+y)|≤e²|Q₀|. Apply translated averages to v, bounded
by one. This pointwise estimate uses the construction of P, not just
the stated ℓ² bound on v.

Take τ=δ²/64, C={a∈A:h(a)≥τ} and w=1_{A minus C}. Then

    ||Pw||₂² = ⟨w,P²w⟩ ≤ ⟨w,h⟩ ≤ τn.

Use property 2 for this one test and property 3, covering their
exceptions at the stated cost. For each remaining s,

    ⟨w,R_s u⟩ ≤ en + ⟨Pw,R_s u⟩ ≤ (e+√τ)n,
    ⟨h,R_s u⟩ = ⟨v,R_s v⟩ ≥ (δ−e)n.

Thus η=δ/2 works. For y∈Q we have h(a−y)≥τ/2 on a∈C,
and ⟨h,R_{s−y}u⟩≥(δ−2e)n by the ℓ² bound. Summing h over
the integers gives |C−Q|≤2n/τ. Summing ⟨h,R_x u⟩ over x gives n²,
so |S−Q|≤2n/δ. Take K=128/δ².

Finally Q is a proper symmetric progression of size ≥n^(1−o(1)),
rank r with r log log n=o(log n). For large n its rank is positive.
Shrink its coordinate half-lengths l_i to floor(l_i/(10r)) to
obtain W. Each size ratio is at least 1/(30r), so |W|≥n^0.99
eventually. The product of expanded coordinate lengths bounds
|Q+W| from above by exp(1/10)|Q|, without requiring properness
on the expansion. This proves all assertions.
