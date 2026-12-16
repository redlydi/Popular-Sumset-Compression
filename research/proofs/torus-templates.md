# PROVEN • A general upper bound with an iterated logarithm

For every fixed 0<δ<1, every n-element set A of integers has a subset
B covering all s with at least δn ordered representations, with

    |B| = Oδ( √n · (log log n)^(3/2) ).

The estimate is asymptotic. Take A itself for bounded n. It does not
remove the final iterated logarithm. This proof is independent of the
majority theorem, Fourier smoothing and the marginal grid criterion.

## 1. Localization and parameters

By sections 1–3 of [interval-reduction.md](interval-reduction.md)
it suffices to prove the assertion under

    |A−A| ≤ n (log n)^C

for an absolute fixed C, at any fixed positive threshold. Indeed each
of Oδ(1) pivot sets A' has size Θδ(n), polynomial logarithmic difference
growth and preserves ≥δ³n/32 representations per assigned sum. The sparse
repairs already cost Oδ(√n). No integer model or interval assumption
is needed here. Relabel the local parameters as A,n,δ.

Put L=log n, l=log L, k=floor(c L/l), where c=1/(1000(C+100)),
and d=ceil(L/(40l)). We will handle one round at expected cost
Oδ(√(n log k)) and miss any fixed requested sum with probability
≤exp(−cδ k) for some cδ>0. The characters used within a round are
conditioned on its random shifts, so we give the dependence details.

## 2. A random common pattern

Draw b,a₁,...,a_k independently uniformly from A. Put t_i=a_i−b and

    X = { x∈A : x+t_i∈A for all i }.

Conditionally on the ordered pattern T=(t_i), b is uniform in X:
every feasible x determines just one generating tuple. Since there
are ≤|A−A|^k possible patterns,

    Pr(|X|<n^0.9) ≤ n^0.9 |A−A|^k / n^(k+1) ≤ n^(−0.09).

Also repeats among the t_i occur with probability ≤k²/(2n).
Abort a round on either event, returning the empty set.

For a fixed popular s call x∈X bad if fewer than δk/2 indices have
s−x−t_i∈A. Write q_s(T) for the bad fraction in X, even on aborted
patterns. By the conditional law just proved and the independent draws,

    E_T q_s(T) = Pr(b bad) ≤ exp(−δ k/8).

Crucially we will not assume this bound holds pointwise in T.

## 3. Aligning the pattern and sampling centers

Set R=√(n log k)/k. Choose integers m_j between 2 and L^22 with
R≤M=∏_{j=1}^d m_j≤2R. For example mix floor and ceiling of R^(1/d)
and stop when the product first reaches R. This is possible since
log R/d=(20+o(1))l. Partition the d-torus into M half-open equal
rectangles with side lengths w_j=1/m_j.

Fix any nonaborted T. Independently in every coordinate j take a
uniform frequency α_j on ℝ/ℤ conditioned on

    ||α_j t_i||_{ℝ/ℤ} ≤ r_j = w_j/(20d)   for every i.

The conditioning event has Haar measure ≥(r_j/2)^k ≥ n^(−0.04)
for large n. Indeed partition the k-torus into at most (2/r_j)^k
equal cells of side ≤r_j. Two independent uniform frequencies give
vectors (α t_i)_i in the same cell with probability at least the
reciprocal by Cauchy–Schwarz. Their difference is uniform and meets
the constraints. The last estimate uses log(2/r_j)≤25l and our c.

Take independent uniform bias vectors β,ζ on the d-torus, independent
of these frequencies. Use maps

    F(x)=α x+β,       G(y)=α y+ζ,       J(s)=α s+β+ζ,

so J(x+y)=F(x)+G(y). For each cell with lower corner v, use the
candidate box ∏[v_j,v_j+r_j). Among x∈X mapping by F into that
box, select one uniformly if possible. Insert its k points x+t_i
into the first list. This costs ≤kM. The choices use F,T only.

### Why conditioning does not bias the chosen row too much

Fix a cell independently of F. Put p=∏ r_j=1/(M(20d)^d).
Then p≥n^(−0.55) for large n, since d log(20d)=(1/40+o(1))L.
With probability ≥1−n^(−0.2) the candidate count is ≥|X|p/2.
Reveal coordinates successively. On previous success there are at
least |X| times the preceding product of r_j times (1−1/(3d))^(j−1)
survivors. If the next frequency were unconditioned, indicators of
landing in its interval for distinct integers are pairwise independent:
the map (α_j,β_j) ↦ (α_j x+β_j,α_j x'+β_j) is a surjective torus
endomorphism for x≠x'. Thus the mean μ_j is ≥|X|p/2≥n^0.35/2 and
variance ≤μ_j. Chebyshev bounds the probability of losing more than
the relative margin 1/(3d) by 9d²/μ_j. Conditioning at THIS coordinate
costs a factor ≤n^0.04. Earlier choices are independent of this
coordinate. Sum over d steps and use (1−1/(3d))^d≥1/2.

For the target s its cell is determined by J(s). Conditional on T,
J(s) is uniform independently of (α,β), thanks to ζ. Thus the same
estimate applies. For any fixed cell the expected bad count is exactly
q_s(T)|X|p by uniformity of β. On the good count event divide this
count by at least |X|p/2. The chance of an empty candidate box or a
bad selected x for this target is ≤n^(−0.2)+2q_s(T). The target cell
does not have to be independent of the second list below.

## 4. Sharing one small list of partners across all cells

Use the single window W=∏[−2r_j,w_j+r_j] modulo one, of volume
≤exp(3/20)/M. Let Y={z∈A:G(z)∈W}. Its conditional expected size
given T is ≤exp(3/20)n/M by uniform ζ.

For every y with at least δk/2 indices satisfying y−t_i∈Y we want
one such partner in Y'⊆Y. There are ≤2|Y|/δ such y by counting
incidences. The t_i are distinct. Sample Y at rate
min(1,4 log k/(δk)), then add one partner per missed y. Each miss
probability is ≤k^(−2), so some Y' costs Oδ(|Y| log k/k).
Choose such a list for each realization, for instance by exhaustive
minimization. This step is simultaneous over all good y, with no
independence from the first list needed.

For a good selected center x in the target cell, y=s−x satisfies
G(y)=J(s)−F(x) in ∏[−r_j,w_j] modulo one. Hence every available
y−t_i lies in Y by alignment. At least δk/2 are available. The list
Y' supplies one, and together with x+t_i it represents s exactly.
The torus is used only for selection. It introduces no false integer
sums.

## 5. Summation

Expected cost per round is

    kM + Oδ(n log k/(kM)) = Oδ(√(n log k)).

For any fixed target the miss probability is bounded by

    n^(−0.09) + k²/(2n) + n^(−0.2) + 2 exp(−δk/8)
    ≤ exp(−δk/16)

eventually. Use ceil(48L/(δk)) independent rounds, forming the union.
The expected number of misses is ≤(n/δ)n^(−3). Repair each with
at most two points. The expected total size is Oδ(√n l^(3/2)),
so a deterministic witness exists. This proves the claimed bound.

The two losses are distinct. Repetition costs Oδ(log log n) because
k is of order log n/log log n. The square root of the other factor
comes from the hitting-set estimate inside the shared window.
