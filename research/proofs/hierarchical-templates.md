# A hierarchy of common patterns for popular sums

**Theorem (written proof for review).** For every fixed 0<δ<1, every
finite A⊂ℤ of size n≥1 contains B of size Oδ(√n) with Pδ(A)⊆B+B.
Counts are ordered and include the diagonal. Constants need not be
uniform as δ decreases. No independence of representation events at
different targets is assumed.

Use [linear neighborhoods](linear-neighborhoods.md). Its inputs are
[endpoint smoothing](endpoint-smoothing.md) and sections 1–3 of
[interval reduction](interval-reduction.md). It suffices to treat one
nonempty S with the following hypotheses, which are the only ones
used below. For fixed K≥1, 0<η<1, sets C⊆A and Q,W⊂ℤ satisfy

    r(s) := |C ∩ (s−A)| ≥ ηn    (s∈S)
    |C−Q|, |S−Q| ≤ Kn
    |Q|, |W| ≥ n^0.99,     |Q+W| ≤ 2|Q|.

All sets are finite. In particular |C|≥ηn, |Q|≤Kn, |S|≤Kn.
All implicit constants below depend at most on K and η. We take n
sufficiently large in these parameters and use natural logs.

## 1. Strategy

A center x carrying a pattern T pays for all x+t, t∈T, in C.
The partner for a target s is y−t, where y=s−x. One partner per
successful y works for *every* center carrying T. The problem is to
pay for the y's where a short T fails.

We pair centers into a binary tree. Moving up one level halves the
number of centers and adds one of two common offsets to y. A longer
pattern at the parent is paid for only once on the first side.
On the second side we pay only for translates of the previous failure
set. The key is to make that set small as a set of integers, uniformly
over all allowed centers, before assigning any target to a center.

## 2. A short pattern with few failed differences

Let X⊆Q be any nonempty set and k≥1 an integer. Put

    a = η/K,    ρ = η/(16K),    λ = ρη/4.

Choose x uniformly from X and independently draw k uniform elements
a_i of C with replacement. Record T=(a_i−x)_{i=1}^k. Conditional on T,
x is uniform on

    Z = {z∈X : z+t∈C for every entry t of T}.

Indeed every such z yields exactly one generating tuple. Since there
are at most (Kn)^k patterns, the probability of |Z|<|X|a^k/4
is at most 1/4 by counting generating tuples.

Write D(T)={y∈ℤ : y−t∉A for every entry t}. For F={s:r(s)≥λn},
we have |F|≤n/λ by counting pairs. Conditional uniformity gives

    E_T [ (1/|Z|) Σ_{z∈Z} |{s∈F:s−z∈D(T)}| ]
       = Σ_{s∈F} (1−r(s)/|C|)^k ≤ (n/λ) exp(−λk).

Choose a realization with the displayed random variable at most
4(n/λ)exp(−λk) and |Z|≥|X|a^k/4. Both hold with probability ≥1/2.

For d∈C−Z define g(d)=|{z'∈Z:d+z'∈C}|/|Z|. The total number of
pairs (c,z)∈C×Z with g(c−z)<ρ is at most ρKn|Z|. Discard z for
which more than ηn/2 values c∈C are of this kind. At most |Z|/8
centers are discarded. Denote the retained set by X'.

For y=s−z with s∈S, z∈X', at least ηn/2 choices c∈C have
s−c∈A and g(c−z)≥ρ. Averaging over z' uniform in Z gives

    E_{z'} r(y+z') ≥ ρηn/2 = 2λn,

since each counted c gives the distinct first summand c−z+z' and
second summand s−c. Thus y+z' belongs to F for at least a fraction
λ of Z, using r≤n. Every such y in D(T) contributes at least λ to
the random variable bounded above for our fixed pattern. Different
y give different pairs (z',y+z') for each z'. Consequently

    |X'| ≥ |X| a^k/8,      X'+T ⊆ C,
    |(S−X') ∩ D(T)| ≤ 4n λ^(−2) exp(−λk).                 (1)

Here and below tuples used in sumsets mean their sets of entries.
The conditioning in the estimate uses Z, not the pruned X'. No
lower bound on |X|/n was needed. Further shrinking X' preserves
the failure-set bound.

## 3. Merging and the size budget

Let L=log n and R=ceil(exp(L^(3/4))). At depth j we will choose
one common integer u_j for all merges from level j to level j+1.
Maintain that no nonzero vector of integer coefficients of absolute
value ≤R gives a zero combination of the chosen offsets.

Given the retained X' at level j, put N=|Q| and take w,w' uniform
independently in W. By Cauchy–Schwarz on the representation counts
of X'+W,

    E |X' ∩ (X'−(w−w'))| ≥ |X'|² / |Q+W| ≥ |X'|²/(2N).

There are at most (2R+1)^(j+1) forbidden new offsets, since a
relation must have a nonzero coefficient at the new position.
Each has probability ≤1/|W|. For j=O(log L) and |X'|≥n^0.9 their
contribution to the expectation is at most n^(−0.99+o(1))|X'|,
less than |X'|²/(4N). Hence we can choose an allowed u_j with

    X_next = X' ∩ (X'−u_j),       |X_next| ≥ |X'|²/(4N).    (2)

Every x in X_next has children x and x+u_j in X'. The requirement
on coefficients concerns only the merge offsets, never the patterns.

Here is an explicit schedule. Define

    b = log(1/a),   C₀ = log 4 + 2 log 8 + 12b,
    c = 1/(100(C₀+b+1)),     D = floor(log₂(cL)),    H = 2^D.

Start with X=Q. For j=0,...,D−1 apply (1) with k_j=(j+1)²,
record T_j, the retained X'_j, and E_j=(S−X'_j)∩D(T_j).
Apply (2) to get the input for the next level. Write X_D for
the input at the top. The log loss h=log(N/|X|) becomes at most
2h+2 log 8+2bk_j+log 4 after a merge. Since
Σ_{j≥0}(j+1)²/2^j=12, the loss at level i before pruning is
≤C₀ 2^i. The bound just after pruning is at most C₀ 2^(i+1)
by the same sum including that stage. Thus all sizes required
in (2) exceed n^0.9 by induction, since N≥n^0.99 and C₀H≤L/100.

At the top use k_D=H. Draw a pattern T_D from X_D and C exactly
as in section 2, conditioning only on |Z|≥|X_D|a^H/4, an event
of probability ≥3/4. Put X_*=Z, of size ≥n^0.95 eventually by
the same budget. For every fixed s∈S,

    E [ |{x∈X_*:s−x∈D(T_D)}| / |X_*| ] ≤ (4/3)exp(−ηH).    (3)

This follows from the unconditioned uniform-center identity, then
division by the conditioning probability. No simultaneous bound
over s is being claimed. All lower levels were fixed before this draw.

## 4. Assigning blocks of cells to trees

We need H nearby cells per tree. The following construction prescribes
the displacements of u_j on a torus, while keeping many choices of
center in a small box. Put d=ceil(√L). Use a d-dimensional rectangular
grid of M cells with m_i equal intervals of width w_i=1/m_i in
coordinate i. We require

    √n ≤ M=∏ m_i ≤ 2√n,      H divides m_1,    log m_i ≤ 2√L.

For instance take m_i=floor(exp(L/(2d))) for i>1 and round
√n/(∏_{i>1}m_i) up to a multiple of H for m_1. The relative loss
from all floors is o(1), and H=O(L) is negligible at this scale.
Group consecutive sets of H cells along coordinate 1, starting at
indices divisible by H. A block has lower corner v. Index its cells
by l=0,...,H−1 and write l=Σ_{j<D} ε_j 2^j in binary.

Take independent frequencies α_i on ℝ/ℤ, each Haar-uniform subject to

    ||α_i u_j − θ_{ij}|| ≤ q_i := w_i/(100dD)      (0≤j<D),
    θ_{1j}=2^j w_1,     θ_{ij}=0 for i>1.                     (4)

Double bars here denote distance to the nearest integer. The
conditioning event in each coordinate has measure ≥exp(−o(L)).
Indeed let f_q(t)=max(1−||t||/q,0). Its Fourier coefficients are
q at zero and sin²(πmq)/(π²m²q) at nonzero m, by convolution of
two interval indicators. Their absolute sum is f_q(0)=1 and the
tail beyond R is ≤2/(qR). Integrate ∏_{j<D} f_q(αu_j−θ_{ij})
over α with q=q_i. The zero vector contributes q^D. All other
surviving vectors have some index beyond R by section 3, hence
total absolute contribution at most 2D/(qR)=o(q^D), as
D log(1/q)=O(√L log L). The product is bounded above by the event
indicator. This proves the assertion even for the nonzero phases.

Independently draw Haar-uniform biases β,ζ on the d-torus. Set

    F(x)=αx+β,    G(y)=αy+ζ,    J(s)=αs+β+ζ.

These letters denote maps in the rest of the proof. For each block
select one uniformly random x∈X_* with

    F(x) ∈ v + ∏_i [0,r_i),      r_i=w_i/(100d),

if there is one. Use no other information in selecting x. A block
with none is left empty. In particular choices can use fresh
randomness independent of ζ. The tree rooted at x has at level j
the centers

    x_j = x + Σ_{j≤h<D} ε_h u_h

as the high bits vary. They belong to X'_j for j<D by (2),
and x_D=x belongs to X_*. For each center insert all x_j+t with
t in T_j in the first list. These are in C. The total cost is at most

    (M/H) (H + Σ_{j<D} (H/2^j) k_j) ≤ 13M.                   (5)

## 5. Sampling a nearly uniform root for a fixed target

Fix the top pattern and a particular block. Let p=∏ r_i.
Then p=1/(M(100d)^d)≥n^(−0.55) for large n. Except with probability
≤n^(−0.2) the candidate count is at least |X_*|p/2.
To see this, expose (α_i,β_i) one coordinate at a time. Given the
past, with *unconditioned* fresh α_i,β_i the new interval indicators
for distinct surviving integers are pairwise independent, since the
two-output integer matrix has nonzero determinant and so maps the
two-torus onto itself with Haar output. If earlier counts met their
successive lower bounds, the new unconditioned mean μ is at least
|X_*|p/2≥n^0.4/2. Here each bound multiplies the preceding count by
r_i(1−1/(3d)), and (1−1/(3d))^d≥1/2. Chebyshev bounds failure by
9d²/μ. Conditioning on (4) costs only exp(o(L)) in this coordinate.
Earlier coordinates are independent of this conditioning. Summing
over i proves the count assertion.

For fixed s, the block of J(s) is independent of (α,β) given the
patterns, by the independent ζ. Thus the same count estimate holds
in this block. Each bad root for s in (3) lands in any fixed candidate
box with probability p by β. On the good count event divide the bad
count by |X_*|p/2 to bound the probability of choosing a bad root.
Averaging and using (3), the probability that the block is empty
or its chosen root is bad is at most

    n^(−0.2) + (8/3) exp(−ηH).                                (6)

## 6. Shared second list and exact recovery

For a target with J(s) in cell l of a nonempty block, follow its
bits down the chosen tree. Let y_j=s−x_j. In particular
y_j=y_{j−1}+ε_{j−1}u_{j−1} for 1≤j≤D. By (4) and the root box,

    G(y_0) = J(s)−F(x_0) ∈ V := ∏_i [−2r_i,w_i+2r_i]

modulo one, since the accumulated coordinate error is at most
Dq_i=r_i in addition to the root uncertainty. Volume of V is
≤exp(4/100)/M. Define

    V_j = ⋃_{ε_0,...,ε_{j−1}} (V + α Σ_{h<j} ε_h u_h).

Then G(y_j)∈V_j and vol(V_j)≤2^j exp(4/100)/M.
The sets below are defined without knowing the chosen roots:

    Y_0 = S−Q,
    Y_j = E_{j−1} ∪ (E_{j−1}+u_{j−1})       (1≤j≤D).

At each level, for every y∈Y_j with G(y)∈V_j and y∉D(T_j),
insert one available y−t∈A, t∈T_j, in the second list. This works
for any center that carries the whole pattern. The lists Y_j are
fixed before the torus draw. Given α, uniform ζ yields expected cost

    ≤ exp(4/100) (Kn + 8n λ^(−2) Σ_{j=1}^D 2^j exp(−λj²))/M
    = O_{K,η}(√n).                                             (7)

The series converges for each fixed λ>0. We do not condition this
cost estimate on the selected block of any target.

Indeed y_0∈Y_0. If the level j−1 test fails, y_{j−1}∈E_{j−1}
because x_{j−1}∈X'_{j−1}. Thus y_j is in Y_j. At the first
successful test the two lists contain x_j+t and y_j−t, giving s
in the integers. If all tests fail the root is bad. This proves
that (6) bounds the miss probability. There is no requirement
that the t's be aligned on the torus.

## 7. Conclusion

Since H>cL/2, (6) is ≤n^(−γ) eventually for
γ=min(1/10,ηc/4)>0. Repeat independently ceil(2/γ) times,
including the top draw. The expected number left is ≤Kn·n^(−2).
Repair each individually with two elements of A. By (5) and (7)
the expected total size is O_{K,η}(√n), hence some realization
suffices. Union over the boundedly many families and add the initial
repairs. For the bounded range of excluded n use A itself, increasing
the constant only in terms of δ. This proves the theorem.

In particular the argument applies at 1/2, 1/3, 1/4 and every smaller
fixed positive threshold. It implies PSCC(δ₀) ⇒ PSCC(c'δ₀) for
0<c'<1 by proving the consequent directly. It does not construct
a lower-threshold witness by calling a higher-threshold oracle.
