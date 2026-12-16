# PROVEN • Localizing majority targets, with cheap exact repairs

Fix δ>1/2, L=log n and S=Pδ(A). Constants throughout may depend on
δ. We prove that after covering some targets at cost Oδ(sqrt n),
either no targets remain or the remainder U has D=U−U satisfying

    n/L^6 ≤ |D|,     |2D| ≤ n L^Oδ(1).

All arguments are for sufficiently large n. A polylogarithmic factor
means a fixed power of L, never a power depending on n.

## Sparse repair rule

### Small-family rule

For any family F⊆S with |F−F|≤n/L^b (fixed b≥4), cost is
Oδ(sqrt(n) L^(1−b/2) sqrt(L)) plus Oδ(L).
Indeed take t=ceil(sqrt(n) L^((1−b)/2)) distinct rows in F,
or cover F directly if smaller. A uniform sample of ceil(3|F−F|L/t)
differences hits all s−T for this row set T by a union bound.
Each assignment s=t_i+d succeeds at a uniform anchor a∈A with
probability ≥2δ−1: at least (2δ−1)n elements x in A have both
t_i−x and s−x in A, and a=t_i−x works. Use Oδ(L) common anchors.
This proves the stated bound.

### Dense neighborhoods with few allowed differences

When each s in a family F⊆S has ≥θ|F| DISTINCT t in F with s−t∈E,
|E|≤n/L^b, the same cost bound holds with θ-dependent constants.
If |F|≥t (the sample size above), take a uniform t-subset. By the
hypergeometric lower tail and a union bound, simultaneously ≥θt/2
neighbors survive per target. Now sample ceil(6|E|L/(θt)) differences
and use the same common anchors.

## Decomposition of A

Set ξ=(δ−1/2)/4. Greedily remove disjoint pieces X_i of size
≥n/L^a and doubling ≤L^a until the remainder R has additive energy
≤ n³/L^8. Such a fixed a exists by the polynomial
Balog–Szemerédi–Gowers theorem: if E(R)>n³/L^8 then
|R|≥n/L^(8/3), and E(R)≥|R|³/L^8. Enlarge a to absorb constants.
There are ≤L^a pieces. Write E(R)=Σ_d |R∩(R+d)|².

First consider the family F of sums s with ≥ξn partners
B_s={x∈A:s−x∈R}. On EVERY subfamily G⊆F, averaging gives
Σ_{s,t∈G}|B_s∩B_t|≥ξ² n |G|² by Cauchy–Schwarz. Thus a positive
fraction of ordered pairs have intersection ≥ξ² n/2, and all their
differences lie in E={d:|R∩(R+d)|≥ξ² n/2} of size Oδ(n/L^8).
We explain the cost carefully. At least a fixed fraction of G have
degree ≥θ|G| into G for θ=ξ²/4, by averaging. Cover these using
the dense-neighborhood rule with candidate rows G (the proof only
needs the degree condition for the targets being covered). Remove
them and repeat Oδ(L) times. Taking b=7 absorbs constants and the
total cost is Oδ(sqrt n).

## Aligning the structured pieces

For every remaining s define I_s={i: |X_i∩(s−A)|≥ξ|X_i|}.
Their total weight Σ_{i∈I_s}|X_i| is ≥(δ−2ξ)n>n/2.
Hence I_s and I_t intersect for every two remaining targets.
Write S_i={s:i∈I_s}. Each S_i is covered by polylogarithmically
many translates of X_i−X_i: take maximal disjoint s−X_i, whose
intersections with A have size ≥ξ|X_i|. Thus every fixed sum and
difference of boundedly many copies of S_i has size ≤n L^Oδ(1)
by Plünnecke–Ruzsa applied to X_i.

For each pair i,j (including equality), remove the original
intersection F=S_i∩S_j if |F−F|≤n/L^b, where b=4a+10.
The small-family rule summed over ≤L^(2a) pairs costs Oδ(sqrt n).
If any targets remain choose one s₀. They all belong to the union
of S_i for i∈I_{s₀}. For every two such indices, the ORIGINAL
intersection has difference set H of size >n/L^b. Write D_i=S_i−S_i.
For all those indices i,j, H lies in both D_i,D_j. In particular
for a fixed index j and each i,

    |D_i−D_j| ≤ |D_i−H| |H−D_j| / |H| ≤ n L^Oδ(1)

by Ruzsa's triangle inequality. As |D_j|>n/L^b and |2D_j| is
polylogarithmic times n, Ruzsa covering puts each D_i in a
polylogarithmic union of translates of D_j−D_j (take maximal
disjoint x+D_j). All remaining sums lie in s₀+⋃ D_i.
Plünnecke–Ruzsa for D_j now gives |2(U−U)|≤n L^Oδ(1).
Finally apply the small-family rule if |U−U|<n/L^6.
