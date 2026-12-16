# PROVEN • Simultaneous smoothing outside cheaply covered targets

All norms use counting measure on the integers. Put u=1_A, n=|A|,
L=log n and e=L^(−1/40). Work for sufficiently large n. Constants
may depend on a fixed lower bound δ₀>0 for the popularity threshold.
Let R_s h(x)=h(s−x), τ_y h(x)=h(x−y).

After covering some targets at cost O_{δ₀}(√n), the rest of
P_{δ₀}(A) can be divided into O_{δ₀}(1) groups U. For each group
there is a symmetric averaging operator P (convolution with a
uniform probability on a finite proper symmetric progression)
and a proper symmetric progression Q of size at least n^(1−o(1))
and rank o(log n/log log n) such that, with v=Pu,

1. 0≤v≤1, Σv=n, and ||τ_y v−v||₂≤e√n for all y∈Q.
2. For any fixed test w with ||w||₂≤√n, all s∈U except a family
   coverable at cost O_{δ₀}(√n) satisfy
   |⟨w,R_s(u−v)⟩|≤e n. The exceptional cover may depend on w.
3. At the same cost, |r_A(s)−⟨v,R_s v⟩|≤e n outside exceptions.

We may use a bounded number of tests chosen successively after P is
known. We never take a union over all possible tests.

## Localization with the original threshold intact

Use sections 1–3 of [interval-reduction.md](interval-reduction.md)
at δ₀, stopping BEFORE replacing A. In each pivot group U there
is a set X⊆A giving at least δ₀³ n/32 choices x∈X with s−x∈A
for every s∈U. For D=U−U we have

    |U−X|, |2D| ≤ n L^b

for a fixed b≥1: both U and X were covered by polylogarithmically
many translates of a common set D_j−D_j of controlled fixed-order
growth. Enlarge b to absorb constants. If |D|<n/L^8 use the sparse
family rule of that file to cover U entirely. Below |D|≥n/L^8.

## Cheap exceptional graphs

Fix B=4b+40. For symmetric E⊆D with |E|≤n/L^B, any F⊆U whose
graph of distinct vertices joined by s−t∈E has independence number
≤L can be covered at cost O_{δ₀}(√n).

In any induced graph on m≥2L vertices the average degree is ≥m/L−1
by Turán's theorem on the complement, so at least a fraction
1/(4L) have ≥m/(4L) neighbors. Put t₀=ceil(√n L^(−b−6)).
If m<t₀ repair directly and stop. Otherwise choose t₀ distinct
candidate rows from the graph; by hypergeometric concentration
and a union bound we can retain ≥t₀/(8L) neighbors per high-degree
target. Sample ceil(32 |E| L²/t₀) differences uniformly from E.
With positive probability they match all these targets to retained
rows (per-target miss ≤exp(−4L), at most n/δ₀ targets).
For s=t+d and any x∈X with s−x∈A, the anchor a=t−x is in U−X.
It realizes t−a=x and d+a=s−x. Thus O_{δ₀}(L^(b+1)) anchors
sampled from U−X suffice simultaneously. Insert available elements
from the two translated lists only. The cost over O(L²) rounds is

    O_{δ₀}(L^(b+3)(t₀ + 1 + |E| L²/t₀)) = O_{δ₀}(√n).

This argument avoids assuming any positive intersection of the
partners of s and t. The anchors themselves need not belong to A.

## Common almost periods with a varying tolerance

Set κ=e²/1000. Starting at r=u, while more than n/L^B differences
d∈D have |⟨r,τ_d r⟩|>κn, choose a same-sign subset W_j of these
with size ≥n/(2L^B). Write r_j for the current residual and v_j
for the average of τ_d r_j over W_j. Subtract c_j v_j where
c_j is the sign times κ. Squared norm drops by ≥κ² n, so J≤κ^(−2)
steps suffice. We have u=f+r, f=Σ c_j v_j, ||r||₂≤√n,
Σ c_j²≤1 and |⟨r,τ_d r⟩|≤κn off the symmetric exceptional set E
of size ≤n/L^B in D.

Approximate each v_j with k=ceil(10^6/e²) independent samples,
independently across j. The expected squared error of the SUM f
is ≤Σ c_j² n/k≤n/k by centering. At least half the tuples have
error ≤e√n/100. Add one common shift from D to all coordinates.
Counting outputs in (2D)^(kJ) gives a single output with shift set T
of size at least

    |D|/2 · ∏_j (|W_j|/|2D|)^k ≥ n exp(−O_b(e^(−6) log L)).

For J=0 take T=D. The same empirical sum approximates τ_t f for
all t∈T. Hence ||τ_y f−f||₂≤4e√n/100 for y∈2T−2T.
The log doubling of T is O_b(L^(6/40) log L) since |2T|≤|2D|.
By [Sanders, Theorem 1.1](https://arxiv.org/pdf/1011.0107),
2T−2T contains a proper symmetric progression Q₀ of rank
O_b(L^(36/40)(log L)^6) and size ≥n exp(−O_b(L^(36/40)(log L)^7)).
In particular rank times log L is o(L). The letter e denotes
our tolerance, not the base of natural logarithms.

Take P uniform averaging on Q₀. Shrink its coordinate half-lengths
l_i to floor(e² l_i/(10 max(1,rank))) to get Q, dropping singleton
axes. This loses exp(o(L)) in volume by multiplying the coordinate
ratios. For y∈Q, coordinate overlap gives symmetric difference of
Q₀ and Q₀+y at most e² |Q₀|. Young's inequality proves property 1.
Also ||(I−P)f||₂≤4e√n/100, and ||(I−P²)f||₂≤8e√n/100 by contraction.

## Testing the residual

For either operator J₀=I−P or I−P², it commutes with reflection,
is self-adjoint and has norm ≤2. If |⟨w,R_s J₀u⟩|>en then
|⟨J₀w,R_s r⟩|>en/2. For any independent subset of m such s,
choose signs aligning these last correlations. The squared norm
of the signed sum of the reflected residuals is ≤n(m+κm²) by
the difference bound. Thus

    m e n/2 ≤ 2 n √(m+κm²),   m ≤ 1/(e²/16−κ) ≤ L

for sufficiently large n. The exceptional graph lemma applies.
Taking I−P gives property 2, and I−P² with w=u gives property 3
because ⟨u,R_s P²u⟩=⟨v,R_s v⟩.
