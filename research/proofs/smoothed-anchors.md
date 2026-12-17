# PROVEN • Removing the logarithm for every fixed δ > 4/5

This supersedes the threshold in [linear-density.md](linear-density.md).
All logarithms used for growth rates are natural. We use its priority
chart argument and [adaptive-grid.md](adaptive-grid.md).

## A distributional criterion

Let S be a set of requested sums. Suppose there are finite nonempty
integer sets W,Z, and fixed constants B,C,γ>0 with

    |Z| ≥ n/(log n)^B,    |W+Z| ≤ |W| (log n)^B,
    |2Z| ≤ Cn,            |S−(2Z−2Z)| ≤ Cn.

Let ν be the law of w+b with w uniform on W and b independently
uniform on A or on −A (one fixed choice of sign). Suppose

    ν(A) + min_{s∈S} ν(s−A) ≥ 1+γ.

Then all S can be covered at cost O_{B,C,γ}(sqrt n).

Proof. Use counting-measure norms on Z (the integer group, distinct
from the finite set Z). Write f=nν as a function, the average of
translates of an indicator of squared norm n. Let τ_h translate a
function by h. For a uniform k-tuple in W^k the empirical mean F
satisfies E||F−f||₂²≤n/k by variance and independence. Fix η=γ/32
and k=ceil(2/η²). At least half the tuples are good, meaning error
≤η sqrt n. Add z diagonally to every good tuple, for every z in Z.
By averaging over (W+Z)^k, there is a tuple u for which

    T={z∈Z : u−(z,...,z) is good}

has size ≥|Z| (|W|/|W+Z|)^k /2 ≥ n/(log n)^O_{B,γ}(1).
For each z∈T the same empirical mean at u approximates τ_z f.
By the triangle inequality and translation invariance,

    ||τ_y f−f||₂ ≤ 4η sqrt n     (y in 2T−2T).

This sampling argument follows the Croot–Sisask method. It does
not need an estimate on |A+W|. As |2T|≤Cn, Sanders' Theorem 1.1
gives a proper symmetric progression Q⊆2T−2T of size n^(1−o(1))
and rank O_{B,C,γ}((log log n)^6), as in linear-density.md.
Also |S−Q|≤Cn. The chart and binary splitting construction there
therefore applies verbatim (the estimates use only these properties).
Each active pair has Y∈Q, X=s−Y. For a drawn from ν the two
success probabilities are the masses of A and s−A under the law
of a+Y. Each differs from its unshifted value by at most 4η by
Cauchy–Schwarz against an n-point indicator, dividing by n.
Take the two original lower bounds reduced by 4η (floored at
zero). Their sum is at least 1+γ−8η. The adaptive grid proves
the criterion. All rates are uniform for the stated fixed parameters.

## Application to arbitrary A

Let ε=1−δ<1/5, S=Pδ(A), D=S−S. Use direct repairs for |S|≤sqrt n,
and the sparse-difference proof in linear-density.md when
|D|≤n/(log n)^4. Otherwise take W=Z=D, b uniform on A.
Since |2D|≤n/(1−4ε), the first three size conditions hold for
large n, for instance with B=6.

There is a subtlety: |5D|≤O(n) does NOT follow from 4ε<1.
We avoid needing that bound by restricting the chart displacements
as follows. For y∈2T−2T we have

    ν(A−y) ≥ 1−2ε−4η,
    ν(s−y−A) ≥ 1−3ε−4η  for every s∈S.

Indeed at zero shift the first inequality without loss follows
by averaging the overlap with A+d over d∈D. The second follows
because reflection about s and translation by −d cost at most
3εn together. The shift loss was proved above, using only the
FIRST THREE size conditions. Take γ=1−5ε. Now sum the second
inequality over DISTINCT x=s−y. For any probability law ν,

    Σ_{x∈ℤ} ν(x−A)=n.

Consequently |S−(2T−2T)|≤n/(1−3ε−4η). This is exactly enough
for |S−Q| in the proof. In fact the fourth size hypothesis of the
criterion can ALWAYS be dropped: the second unshifted marginal
is at least γ, giving the bound n/(γ−4η) by the same reasoning.
Apply the criterion in this strengthened form to finish.

## Further range when there are many popular sums

For δ>2/3 and |S|≥n/(log n)^L with fixed L, take W=S, Z=−S,
b uniform on −A. Now ν(A)≥δ and ν(s−A)≥2δ−1 by the
difference bound on D. Also |W+Z|=|D|≤n/(2δ−1).
To ensure small doubling of Z it suffices to use the standard
Plünnecke–Ruzsa inequality |S+S|≤(|S−S|/|S|)^2 |S|
(which yields a polylogarithmic factor). In the criterion one
may replace |2Z|≤Cn by |2Z|≤Cn(log n)^B: Sanders still sees
polylogarithmic doubling, and the bound on |S−Q| comes from
the marginals. Alternatively take Z=S using the same inequality.
This gives cost O_{δ,L}(sqrt n). Together with sparse differences,
the remaining case for 2/3<δ≤4/5 has sparse S and large D.

References: [Croot–Sisask](https://arxiv.org/abs/1003.2978),
[Sanders, Theorem 1.1](https://arxiv.org/pdf/1011.0107).
