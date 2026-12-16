# PROVEN • Popular sumset compression for every fixed δ > 1/2

Let A be any finite set of n≥1 integers. Write S={s:r_A(s)≥δn},
using ordered pairs. For each fixed δ>1/2 there exists B⊆A with

    |B|=Oδ(sqrt n),       S⊆B+B.

The proof below includes the quantifier over all A. It makes no
claim for δ=1/2. Put L=log n and assume n sufficiently large in
terms of δ. For small n enlarge the constant and take A.

## 1. Inputs and constants

Use [majority-structure.md](majority-structure.md) to cover part
of S and leave U with D=U−U, |D|≥n/L^6, |2D|≤n L^Oδ(1).
Stop if empty. Write u=1_A, τ_d v(x)=v(x−d), R_s v(x)=v(s−x).
Norms and inner products use counting measure on the integers.

Put σ=δ−1/2, z=σ²/1000, κ=(z/16)², and m=ceil(sqrt(n)/L³).
If |U|≤m repair directly. We construct a single large progression
and a single sparse set of exceptional differences, before choosing
any target weights.

## 2. A decomposition with simultaneous almost periods

Start with r=u. While there are more than n/L^8 elements d of D
with |⟨r,τ_d r⟩|>κn, choose a same-sign set W of at least n/(2L^8)
such elements. Let v be the average of τ_d r over W and replace
r by r−sign·κv. Since ||v||₂≤||r||₂≤sqrt n and
sign·⟨r,v⟩>κn, squared norm drops by ≥κ²n. Thus after at most
κ^(−2) steps, u=f+r where f is a signed sum of the subtracted
terms and

    ||r||₂≤sqrt n,   |⟨r,τ_d r⟩|≤κn  for d∈D outside E,
    E⊆D,            |E|≤n/L^8.

There is a proper symmetric progression Q of size n^(1−o(1))
and rank Oδ((log log n)^6) such that

    ||τ_y f−f||₂ ≤ z sqrt n /4           for every y∈Q.

Here are the details ensuring common periods. For each of the J
averages v above use k independent samples from its own W applied
to its own pre-update residual. The expected squared error is ≤n/k.
With e=z/(16(J+1)), choose k≥2(J+1)/e², rounded up. At least half
of the joint tuples approximate every average within e sqrt n.
Add the same d∈D to every coordinate of every good tuple. The
number of possible outputs is at most |2D|^(kJ), so a fixed output
has a set T⊆D of shifts of cardinality at least

    (|D|/2) ∏_{j=1}^J (|W_j|/|2D|)^k ≥ n/L^Oδ(1).

For J=0 take T=D. The same output empirical averages approximate
all translates by T. Hence on 2T−2T the error per average is at
most 4e sqrt n by triangle inequality. Summing with coefficients
of magnitude κ gives the claimed bound. Sanders' Theorem 1.1
applied to T,T, with |2T|≤|2D|, gives Q⊆2T−2T with the stated
size and rank. We do not assume |S−Q| is small at this point.

## 3. A game with capped target weights

A target player chooses a distribution λ on U with λ_s≤1/m.
The other player has two types of actions, viewed as payoff vectors
on U.

* A row distribution π on U with π_t≤1/m pays (σ/κ)π(s−E) at s.
* A probability law ν supported on U−A with
  ||τ_y ν−ν||₂≤z·10/(σ sqrt n) for every y∈Q pays
  ν(A)+ν(s−A)−1 at s.

For every λ the second player can obtain expectation ≥σ.
Indeed if Σ_{s,t}λ_s λ_t 1_E(s−t)≥κ, take π=λ for a payoff ≥σ.
Otherwise set g=Σ λ_s R_s u, so 0≤g≤1 and Σ_x g(x)=n.
The residual part has squared norm

    ||Σ λ_s R_s r||₂² ≤ (κ+κ)n,

by expanding the square (autocorrelation is even) and using
Cauchy–Schwarz on the exceptional pairs. Since Q is symmetric,
the f part has translation error at most z sqrt n /4. Thus
||τ_y g−g||₂≤(z/4+2√(2κ)) sqrt n ≤ z sqrt n for y∈Q.

Define h(t)=min(1,t/(2(1−t))) on [0,1), h(1)=1.
It is 9/2-Lipschitz, h(t)≤3t/2 and for a∈{0,1}

    h(t)(a+t−1) ≥ 2at−(a+t)/2.

For a=0 this follows from the cap definition; for a=1 below
2/3 multiply through by 2(1−t) and use (2t−1)²≥0. Above 2/3
it reduces to t≤1. Since Σ u g≥δn by popularity, summing gives

    Σ h(g)(u+g−1) ≥ 2σ n.

Consequently H=Σ h(g) lies between 2σn and 3n/2. The normalized
law ν=h(g)/H is supported on U−A. Its translation error meets
the game bound by Lipschitz continuity. Its expected payoff is
≥4σ/3≥σ, as required.

## 4. Extracting a common law and repairing exceptions

By finite-dimensional minimax on compact convex sets (use the
convex hull of the action vectors), a mixture guarantees ≥σ against
every capped λ. Hence its payoff is ≥σ at all but fewer than
m targets: if m were strictly below σ use their uniform distribution.
Only this implication is needed. Repair those exceptions directly.
Each action class is convex, so the mixture reduces to one π and
one ν with their respective weights, omitting absent classes.

For targets with π(s−E)≥κ/2 when the row class is present, include
each row t independently with probability mπ_t. The expected size
is m and the expected number of neighbors of each such target is
≥mκ/2. Chernoff and a union bound give simultaneously ≤2m rows
and ≥mκ/4 DISTINCT neighbors per such target for large n.
If there are such targets, sample ceil(12|E|L/(mκ)) differences
from E. With positive probability all these targets have a selected
row and matching difference (miss probability ≤n^(−3) each).
Use the common-anchor argument of the small-family rule in
majority-structure.md: Oδ(L) anchors suffice, at cost

    Oδ(L(m+1+|E|L/m))=Oδ(sqrt n).

This use of the cap is essential. Large probability on one row would
not guarantee many distinct partners.

For all remaining targets V, the row contribution is less than σ/2
(or absent), so a law action must be present if V is nonempty.
Its weight is at most one. Hence the normalized law satisfies

    ν(A)+ν(s−A) ≥ 1+σ/2.

In particular the loss
per translated marginal is ≤10z/σ=σ/100 by Cauchy–Schwarz.
If V is empty we are done.

## 5. Endgame

For every s∈V and y∈Q,

    ν(A−y) ≥ ν(A)−σ/100,
    ν(s−y−A) ≥ min_{t∈V}ν(t−A)−σ/100 ≥ σ/2−σ/100.

Since Σ_x ν(x−A)=n, this gives |V−Q|≤n/(σ/2−σ/100).
Use the priority charts and binary split in
[linear-density.md](linear-density.md), replacing S there by V.
The geometric argument needs only this bound and the stated rank
and size of Q. In every regrouping the right summand Y lies in Q
and X=s−Y. With a drawn from ν the two success marginals for
X−a and Y+a therefore sum, even using separate uniform lower
bounds, to ≥1+σ/2−2σ/100. Apply
[adaptive-grid.md](adaptive-grid.md) to cover V. The sum of the
costs of all stages is Oδ(sqrt n).

## Dependencies

Polynomial Balog–Szemerédi–Gowers, Ruzsa covering and triangle,
Plünnecke–Ruzsa, Sanders' Bogolyubov–Ruzsa theorem and elementary
finite-dimensional minimax. The simultaneous sampling argument
is a Croot–Sisask type proof. See the second-session bibliography.
