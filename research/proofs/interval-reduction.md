# PROVEN • Full PSCC reduces to intervals of polylogarithmic inverse density

There exists an ABSOLUTE exponent C such that the following statement
is equivalent to PSCC:

For every fixed 0<η<1, PSCC with constant depending only on η holds
for every N-element subset of [0,N (log(2N))^C] in the integers,
for all sufficiently large N.

Here and below threshold changes are fixed functions of δ. In particular
this does not reduce to constant density. A counterexample at fixed δ
would yield one in these short intervals at a possibly smaller but
fixed threshold. This result is independent of the majority game.

## 1. Sparse families for arbitrary δ

Let S=Pδ(A), L=log n. Then |S|≤n/δ. Write B_s=A∩(s−A).
If s,t have ≥λn common partners, with λ>0 fixed, the row t and
difference d=s−t work at a uniform anchor a∈A with probability ≥λ:
each common x gives a=t−x, so t−a=x and d+a=s−x belong to A.

Suppose a family F⊆S has sets C_s⊆B_s of size ≥ρn, ρ>0 fixed,
and all pairs with |C_s∩C_t|≥ρ²n/2 have s−t in E, |E|≤n/L^b,
where b≥7 is fixed. Then cost is

    O_{ρ,δ,b}(sqrt(n) L^((5−b)/2) + L²).

Indeed for every nonempty G⊆F, Cauchy–Schwarz gives average
intersection ≥ρ²n. At least a fraction θ=ρ²/4 of rows have
≥θ|G| good neighbors in G (average good-pair fraction ≥ρ²/2).
Cover those rows as targets. If |G|<t=ceil(sqrt(n)L^((1−b)/2)),
use direct repair. Otherwise select t distinct candidate rows from
G uniformly. Hypergeometric concentration and a union bound give
≥θt/2 good partners simultaneously for all these targets. Sample
ceil(6|E|L/(θt)) differences from E with replacement. For each
target its good partners yield DISTINCT differences, so the chance
of missing all is ≤n^(−3). Fix one successful assignment per target.
O_ρ,δ(L) shared independent anchors cover all assignments by a union
bound. Insert only available elements of rows minus anchor and
differences plus anchor. This costs O_{ρ,δ,b}(tL) per round including
rounding. Remove the covered fraction, repeating O_{ρ,δ}(L) times.
In particular the bound applies when |F−F|≤n/L^b by taking C_s=B_s.

## 2. Selecting compatible pieces

By polynomial Balog–Szemerédi–Gowers as in majority-structure.md,
extract disjoint X_i of size ≥n/L^a and doubling ≤L^a for an
absolute a, leaving R of energy ≤n³/L^8. There are ≤L^a pieces.
Take ξ=δ/4. Targets with ≥ξn partners x in A such that s−x∈R
satisfy section 1 with C_s consisting of those x. Indeed good
differences have ≥ξ²n/2 representations in R−R, hence number
Oδ(n/L^8)≤n/L^7. Cover them.

For the other targets let

    I_s={i: |X_i∩(s−A)|≥ξ|X_i|},   w(I)=Σ_{i∈I}|X_i|/n.

Then w(I_s)≥δ/2=:β. Write S_i for the targets with i∈I_s.
As before, S_i is covered by Oδ(L^a) translates of X_i−X_i:
a disjoint family of s−X_i consumes ≥ξ|X_i| elements of A per
member. Thus every fixed-order signed sum of X_i and S_i has
size ≤Oδ(n L^O(1)) by Plünnecke–Ruzsa, with absolute exponents
for fixed orders.

For each i,j, including i=j, remove S_i∩S_j when its difference
set has size ≤n/L^b with b=4a+12 (increase a to ≥1).
Use the original S_i throughout. Section 1 summed over ≤L^(2a)
families costs Oδ(sqrt n). Let U be the remainder.

Choose a maximal list of pivots p in U with pairwise
w(I_p∩I_q)<β²/2. There are at most 2/β² by expanding the second
moment of the sum of their indicators on the weighted indices
(total weight ≤1). By maximality each s∈U has a pivot p with
w(I_s∩I_p)≥β²/2. Assign it to one such pivot.

## 3. Compressing the ambient set for one pivot

Fix p and let V be its assigned targets, J=I_p and X=⋃_{i∈J} X_i.
Ignore empty groups. Each s∈V has ≥ξβ² n/2=δ³ n/32 ordered pairs
whose first coordinate is in X. Define

    A' = X ∪ (A ∩ (V−X)) ⊆ A.

Thus N=|A'| is between βn and n and these pairs survive in A'.
We claim |2A'−2A'|≤Oδ(n L^O(1)) with an absolute exponent.

Choose j∈J and put D_j=S_j−S_j. For i∈J let
H=(S_i∩S_j)−(S_i∩S_j). It has size >n/L^b because p survived.
With Z_i=X_i or S_i, Ruzsa's triangle inequality gives

    |Z_i−D_j| ≤ |Z_i−H| |H−D_j| / |H| ≤ Oδ(n L^O(1)).

Use H⊆S_i−S_i in the first factor and H⊆D_j in the second.
Since |D_j|>n/L^b, Ruzsa covering puts each Z_i in polylogarithmically
many translates of D_j−D_j. This covers X and V since
V⊆⋃_{i∈J} S_i. Hence A' lies in a polylogarithmic union of
translates of 2(D_j−D_j). Every fixed-order signed sum of D_j
has the required size by the single-piece bound for S_j. This
proves the claim. All products involve fixed orders, independent
of both δ and the number of pieces.

## 4. Integer model with controlled carries

Let M=ceil(10|2A'−2A'|). Choose α uniform on [0,1).
For each nonzero integer d in 2A'−2A', the probability that
||αd||_{R/Z}≤2/M is 4/M. By a union bound fix α avoiding all.
Map x to F(x)=floor(M frac(αx)). Equality of two image pair sums
implies ||α(x+y−z−w)||≤2/M and hence x+y=z+w. The map is
injective by adding a common element. Conversely for any fixed
original sum s, frac(αx)+frac(αy) equals frac(αs) or frac(αs)+1.
The floor carry is 0 or 1. Thus there are at most FOUR image sums
for s, one with ≥δ³ n/128≥δ³N/128 representations.

Since M≤N(log(2N))^C for a sufficiently large absolute C and all
sufficiently large n depending on δ, apply the restricted assertion
at η=δ³/128. Pull back its subset by injectivity; absence of false
equalities ensures it covers every s∈V. Combine Oδ(1) pivots and
the sparse repairs. This proves the nontrivial direction. The
converse is immediate.

In particular, a partial logarithmic improvement in the interval
model with a fixed log exponent transfers unchanged to general sets
by this proof (for bounds sqrt(N) times a nondecreasing factor ≥1).

## 5. One explicit choice: C=5000

This bound is deliberately loose. To audit the absolute exponent,
use [Reiher–Schoen](https://arxiv.org/abs/2308.10245) with loss 1/4
and K=L^8. Whenever the residual energy exceeds n³/L^8 we get
|X_i|≥|R|/(2L^4)≥n/L^7 and |X_i−X_i|≤L^33 |X_i| for large n.
In this bookkeeping use the difference bound in place of doubling:
Plünnecke–Ruzsa with base −X_i and summand X_i bounds any signed
sum of k copies by n L^(33k). Thus use piece-count exponent 7,
intersection cutoff b=4·7+12=40, and at most Oδ(L^7) translates
of X_i−X_i per S_i. This changes no sparse repair.

For tighter accounting use X_j in place of D_j as carrier in
section 3. For Z_i=X_i or S_i,

    |Z_i−H| ≤ Oδ(n L^(3·7+6·33)) = Oδ(n L^219),
    |H−X_j| ≤ Oδ(n L^(2·7+5·33)) = Oδ(n L^179).

Indeed the first involves at most three S_i terms or two and
one X_i, the second two S_j and one X_j. With |H|>n/L^40 the
triangle inequality gives |Z_i−X_j|≤Oδ(n L^438).
Cover by Oδ(L^445) translates of X_j−X_j per Z_i, hence
Oδ(L^452) in total. Both X and V have this cover, so A' lies
in Oδ(L^904) translates of 2(X_j−X_j). This costs exponent

    4·904 + 16·33 = 4144

for |2A'−2A'|/n. Since N≥δn/2, exponent 5000 absorbs the constants,
the factor 10 and the change of logarithm for fixed δ and large n.
