# PROVEN • Improved half-threshold estimate

Write L=log n and e=(log L) L^(−1/4) for sufficiently large n.
For all n-element sets A of integers, a single subset B⊆A covers
every ordered sum of multiplicity ≥(1/2−e)n at cost

    |B| = O( √n · (log n)^(3/8) · √(log log n) ).

In particular this improves the earlier 119/240 exponent and gives
a little-o saving against √(n log n) at δ=1/2. All constants here
are absolute. The threshold approaches half; the statement does not
include any fixed δ<1/2 for all large n.

## 1. A quantity controlling both the slack and the geometry

Use [Fourier smoothing](fourier-smoothing.md) with δ₀=1/3 and
retain only the required targets. In each of O(1) groups pay O(√n)
for the exceptions in properties 2 (test u) and 3 of
[the smoothing lemma](endpoint-smoothing.md). For the remaining V,

    ⟨v,R_s v⟩ ≥ (1/2−2e)n,     ⟨u,R_s v⟩ ≥ (1/2−2e)n.

Stop on empty groups. Write

    M=||v||₂²/n,    a=max(M−1/2,0),
    b=Σ_{v(x)≤1/4} v(x)/n,     α=e+a+b.

We have M≥1/2−2e, ||v−R_s v||₂²≤(2a+4e)n, 0≤v≤1 and Σv=n.
Let H={v≥1/8}. Then |H|≤8n. For any s∈V,

    |H △ (s−H)| ≤ C α n.

Indeed the number of points with v in [1/16,1/4] is at most 16bn,
and any change of membership outside that band costs ≥1/16 in
absolute difference. The same argument for y∈Q gives
|H △ (H+y)|≤C α n because ||τ_y v−v||₂≤e√n.

We claim |V−Q|=O(αn). For small enough absolute α, |H|≥n/5:
use ⟨u,v⟩≥(1/2−2e−√(2a+4e))n and discard v<1/8.
Every x∈V−Q reflects H into itself up to C'αn errors. Fix x₀
there. Differences x−x₀ cost ≤2C'αn in symmetric difference.
Every j-fold sum of them, j=floor(c/α) for small absolute c,
therefore preserves an overlap ≥|H|/2. There are at most 2|H|
such sums by pair counting, but at least j(|V−Q|−1)+1 by integer
sumset growth. This proves the claim (αn≫1).
For α bounded below use the law Pv/n: it gives mass ≥1/2−3e on
x−A for x∈V−Q by the first displayed inequality and translation
control. Sum these masses to get O(n)=O(αn).

## 2. A tilted law when α is appreciably larger than e

If a≥6e and b≤1000(a+e), the same law Pv/n gives two lower
marginals M−e and 1/2−3e on A−y and s−y−A, respectively, for
all s∈V, y∈Q. The sum is ≥1+cα with an absolute c>0.

If b>1000(a+e), take w(x)=v(x) ψ(v(x)), where ψ is zero up to
1/4, linear to one at 3/8, and one thereafter. The function
tψ(t) is 4-Lipschitz. Write Z=Σ w. Then n≥Z≥n/10 eventually,
since M n≤(3/8)n+Z. Use ν=Pw/Z. Its two unshifted probabilities
have surplus

    ν(A)+ν(s−A)−1 = ⟨w,v+R_s v−1⟩/Z.

The numerator is at least

    (2M−1+b/2)n − 2 ||v−R_s v||₂².

Indeed replacing v by w in the first factor of ⟨v,2v−1⟩ gains
at least bn/2, as the discarded terms are nonpositive. Also
⟨w,v−R_s v⟩=⟨w−R_s w,v−R_s v⟩/2 by involution.
The bound is ≥(b/2−4a−12e)n. Shifting either event by y∈Q
costs ≤40e in probability, since ||τ_y w−w||₂≤4e√n and P is a
contraction. Thus even the sum of the two separate lower bounds
over all active indices exceeds one by ≥cα. Here ν(A) is common
to all s before shifting.

In either case apply the charts of [linear-density.md](linear-density.md)
with scale N=ceil(αn) (this is a geometric scale, not a change of A).
The number of origins before tiling is |V−Q|=O(N). Rank times
log log N is o(log N), and |Q|≥N^(1−o(1)), since N is between
en and 3n. Choose tile volume 2^floor((2/3)log₂ N) and transferable
bit count 2 log₂(volume)−ceil(log₂ N). The resulting list lengths
are O(√(N/2^m)) and m≥(log₂ N)/4. All partial right sums belong
to Q. [Adaptive repair](adaptive-grid.md) uses n only as a list
scale in its budget, so it applies with N and γ=cα. Explicitly
the nonterminal trial counts are O((d+1)/α²) at depth d, and
terminal counts O(log N/α). The summation there costs

    O(√N/α²) = O(√n α^(−3/2)) ≤ O(√n e^(−3/2)).

This accounts for varying constants and the smaller chart volume.

## 3. Small α and the symmetric cut

In the remaining case a<6e and b≤1000(a+e). Thus
|H △ (s−H)|≤C₀ en uniformly, for some absolute C₀≥1,
and |A∩H|≥n/5. If |V|≤1 repair directly. Otherwise choose a
nonzero difference d of targets in V and put

    W_j=H ∩ ((H+jd) ∪ (H−jd)),  j≥0.

As in [the first cut proof](half-endpoint.md), consecutive sets
differ on ≤4C₀ en points and every reflection s∈V costs ≤3C₀ en.
They go from H to the empty set. Choose the first j with
m=|A∩W_j|≤K en, where K=10^7(C₀+1) is fixed. Then
(K−4C₀)en≤m≤K en. Put A'=A∩W_j. Test w=1_{A'} by property 2,
paying O(√n) for its exceptions. On every survivor,

    r_{A'}(s) ≥ ⟨w,R_s u⟩ −3C₀ en
              ≥ m/8 − 4√(men) −(1+3C₀)en ≥ m/10.

This uses ||v−R_s v||₂²≤16en and v≥1/8 on W_j. Sampling and
individual repair inside A' cost O(√(en log n)).

The total is O(√n (e^(−3/2)+√(eL))), which proves the theorem.
The argument either finishes the target family outright or passes
to a smaller instance at threshold 1/10. That threshold loss
prevents an automatic iteration of the endpoint result.
