# PROVEN • Arbitrarily many independent interval digits

Let A be the image of the box ∏[0,l_i−1] of integer points under
x ↦ a+Σ u_i x_i, l_i≥2. Assume the linear part is injective on the
doubled box ∏[0,2l_i−2] (2-proper). Then PSCC holds with a constant
depending ONLY on δ, with no bound on rank or side lengths.

For a target, write its unique digit vector as (l_i−1+d_i).
Its ordered count divided by n equals ∏(1−|d_i|/l_i). Thus
Σ |d_i|/l_i ≤ D=log(1/δ). Call i exceptional if |d_i|>l_i/8.
There are at most H=floor(8D) exceptions. Fix their index set E.

For i outside E allow one summand digit to range within floor(l_i/8)
of floor((l_i−1)/2), and fix the other at ceil((l_i−1)/2). This
realizes all required central sums. The variable width w_i is at most
l_i/2 (check 2,3 separately, then use 1+l_i/4). For i in E put
w_i=l_i and split its sum range into lower [0,l_i−1] or upper
[l_i−1,2l_i−2]. Fix the other digit at 0 or l_i−1 respectively.
This gives ≤2^|E| choices. In either case the variable side can be
assigned to either summand independently in each coordinate.

Write W=∏w_i ≤ n 2^(−rank+|E|). If W=1 use two points. Otherwise
take the first index where the prefix product reaches √W. Denote the
product before it by U, the crossing width by w, and the remaining
product by V. Give earlier variables to the first side and later ones
to the second. In the crossing coordinate the desired sums form an
interval [b,b+w−1] inside [0,2l−2]. Set q=ceil(√W/U)≤w. For pieces of length ≤q
above l−1 take first digits in [l−q,l−1]
and fix the second digit at end_of_piece−(l−1). For pieces below
l−1 take first digits in [0,q−1] and second digit at the start.
Split at l−1 first (assign equality to lower), so at most w/q+2
pieces are needed. All digits now fit. Costs are ≤2qU≤4√W and
(w/q+2)V≤3√W since V≤√W. Use the refined construction throughout.

Union over all choices. For rank r the cost divided by √n is ≤

    7 · 2^(−r/2) Σ_{j=0}^{min(H,r)} binom(r,j) 2^(3j/2).

The supremum is finite by exponential decay against a fixed polynomial.
Rank zero is immediate. The proof works also if the doubled map has
multiplicity at most a fixed R and A itself has unique digits: one lift
has count ≥δn/R, so use δ/R in the proof. More generally if the
original box volume is ≤Kn and doubled multiplicity ≤R, lift one pair
per actual representation and use δ/(KR), paying √K on descent.

This argument cannot simply drop the multiplicity assumption. Binary
place values give an interval with n=2^r, and each lift with a noncentral
digit loses a factor 2 per such digit. For target n−1+floor(n/3)
the offset is alternating in binary. See the carry example for details.
