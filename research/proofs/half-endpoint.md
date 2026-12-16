# PROVEN • A logarithmic saving at the exact half threshold

Let A be any n-element set of integers and r_A its ordered count.
For all sufficiently large n, write L=log n and e=L^(−1/40).
There is a subset B⊆A with

    |B| = O( √n · (log n)^(1/2−1/240) ),
    {s : r_A(s) ≥ (1/2−e)n} ⊆ B+B.

The same absolute constant works for the half threshold. In particular
f_{1/2}(n)=o(√(n log n)). This does not give O(√n). The exponent
1/2−1/240 equals 119/240.

## 1. Smoothing and two cases

Use [endpoint-smoothing.md](endpoint-smoothing.md) at the fixed
lower bound δ₀=1/3, and restrict to the requested targets.
Work in one of the boundedly many groups. Pay O(√n) for the exceptions
in property 3. For each remaining target s, with u=1_A and v=Pu,

    ⟨v,R_s v⟩ ≥ (1/2−2e)n,    M=||v||₂²/n ≥ 1/2−2e.

Empty families require no work. All constants below are absolute.

### Case A: M ≥ 1/2+6e

Take the anchor probability law ν=Pv/n. Then ν(A)=M, and
ν(s−A)=⟨v,R_s v⟩/n≥1/2−2e. Translating this law by y in the
smaller progression Q of the smoothing lemma costs at most e on any
n-element event, by contraction and Cauchy–Schwarz. Thus for every
active s=X+Y with Y∈Q, a drawn from ν satisfies

    Pr[X−a∈A]≥1/2−3e,     Pr[Y+a∈A]≥1/2+5e.

For the remaining family V, |V−Q|≤n/(1/2−3e) since Σ_x ν(x−A)=n.
Use the priority charts and binary split in
[linear-density.md](linear-density.md). The needed geometric
hypotheses are size ≥n^(1−o(1)), rank r with r log(r+2)=o(log n),
and |V−Q|=O(n). These hold here. The chart argument uses no other
property of the original set of differences. It gives absolute
list constants and ≥(log₂ n)/4 transferable bits. In
[adaptive-grid.md](adaptive-grid.md) take γ=2e. Nonterminal trial
counts are O((d+1)/e²) at depth d by Hoeffding, terminal ones
O(log n/e). The summable depth budgets there give O(√n/e²).
This is smaller than the stated bound.

### Case B: M < 1/2+6e

For EVERY remaining s,

    ||v−R_s v||₂² = 2Mn−2⟨v,R_s v⟩ ≤16en.

The key is to cut out one small set nearly invariant under all
these reflections, and test that very cut against all targets at once.

## 2. A moving cut

Put h=e^(1/3). Choose t∈[1/8,1/4] with
|{x: |v(x)−t|≤h}|≤256hn. Indeed for large n, h<1/16, so only
≤16n points can contribute as Σv=n, each for length ≤2h.
Set H={x:v(x)≥t}. It is finite. For each remaining s,

    |H △ (s−H)| ≤256hn+16en/h² ≤272hn.

This follows by discarding the boundary band and using the squared
norm bound elsewhere.

In fact ⟨u,v⟩ ≥ (1/2−2e−4√e)n after paying the property 2
exceptions for w=u and using ||v−R_s v||₂≤4√(en) for any
surviving target. If there are none, stop. Thus we will use only
|A∩H|≥n/5 for large n.

If at most one target remains, cover directly. Otherwise choose two
distinct targets, and let d be their difference. Composition gives
|H △ (H+d)|≤544hn. For j≥0 form

    W_j = H ∩ ((H+jd) ∪ (H−jd)).

These sets start at H and eventually become empty because d≠0 and
H is finite in the integers. Consecutive sets have symmetric difference
≤1088hn. Each reflection swaps the signs of the translates, so

    |W_j △ (s−W_j)| ≤816hn

for every s, independently of j. Choose the first j with
|A∩W_j|≤100000hn. For sufficiently large n the initial count is
larger, and the step bound yields

    98912hn ≤ |A∩W_j| ≤ 100000hn.

## 3. Preserving representations and finishing

Put A'=A∩W_j and w=1_{A'}. Apply property 2 to this ONE test.
Pay O(√n) to cover the exceptions. For each remaining s,

    r_{A'}(s) ≥ ⟨w,R_s u⟩ − 816hn
              ≥ ⟨w,R_s v⟩ − en − 816hn
              ≥ t|A'| − 4√(en)√|A'| − en − 816hn
              ≥ |A'|/10.

The last line follows from |A'|≥98912hn, t≥1/8 and e/h→0.
The cut was chosen before discarding the last exceptions and hence
remains valid for every survivor. Apply the elementary sampling and
repair bound [bounds.md](bounds.md) at fixed threshold 1/10 inside A'.
The cost is O(√(hn log n)) as claimed. Union over all groups and
exceptional covers. All selected points belong to A.

## Scope of the gain

The contraction to O(hn) points loses the majority threshold.
Iteration with the same lemma is unjustified. The logarithmic gain
uses a tolerance depending on n and is not obtained by substituting
a varying δ into a theorem stated for fixed δ.
