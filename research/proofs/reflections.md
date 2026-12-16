# PROVEN • A quantitative bridge via small-doubling translation sets

Let S consist of sums with at most k missing ordered representations
relative to n (i.e. r≥n−k). Write D=S−S and jD for j-fold addition.
Suppose S is nonempty. Put d(h)=|A minus (A+h)|. Half the symmetric
difference is a translation-invariant metric on translates and reflection
is an isometry. Composing reflections gives d(h)≤2jk for h in jD.
Thus |jD|≤n²/(n−2jk) when the denominator is positive, by counting
ordered differences.

For T nonempty in jD choose maximal C⊆S with c+T disjoint. Then
|C|≤|S+T|/|T| and S⊆C+(T−T). Fix one decomposition s=c+u per target.
For uniform a in A include the elements of
(a+T−T) ∪ (C−a) that belong to A. The assigned pair survives except
with probability ≤(4j+1)k/n=:q by subadditivity and union bound.
With h independent anchors and individual repairs the cost is at most

    h ( |T−T| + |S+T|/|T| ) + 2|S| min(1,q)^h.

This is an existence bound by expectation. It separates the geometric
loss from the simultaneous survival loss.

## Recovery of the power-saving regime

For fixed ε in (0,1) and k≤n^(1−ε) the cost is O_ε(√n).
This regime was already flagged in the project brief. Here is a
self-contained reduction using the classical integer Freiman theorem.
If |S|≤√n repair directly. Otherwise |D|≥|S|. For powers of two
j≤n^(ε/2)/2 all |2jD|≤2n for large n. Some |2jD|/|jD|≤2^(4/ε)
since otherwise the telescoping product over at least
(ε/2) log₂ n−1 steps exceeds 2n.

By Freiman's theorem jD lies in a progression of bounded rank r and
volume O_ε(|jD|). Partition the parameter box into subboxes of volume
≤√n by taking full axes until the next would exceed √n, cutting that
axis into lengths floor(√n/product of full axes), and fixing later
axes. There are O_ε(|jD|/√n) boxes by rounding. Assign one preimage
per point. One box contains ≫_ε√n assigned points T, with
|T−T|≤2^r√n. Also |S+T|≤|(j+1)D|≤2n after translating S by a
member of S. Now q≤5n^(−ε/2), so take h=ceil(2/ε)+1.
Small n can be absorbed into the constant.

## CONDITIONAL • Linear regime

Even without near-symmetry the same argument works if the geometric
cost is Oδ(√n) and the assigned pairs have a common family of Oδ(1)
anchors hitting all but Oδ(√n) targets. For arbitrary T and assignments
the exact good sets are A ∩ (A−u) ∩ (c−A). For example if d(u)≤δn/2
these have size ≥δn/2. If additionally their VC dimension is bounded
in terms of δ, the finite ε-net theorem with ε=δ/2 supplies the anchors.
This sufficient criterion has two unproved hypotheses in general.
At fixed linear k the telescoping argument gives only boundedly many
scales, and even a constant failure probability in independent trials
need not yield O(√n) expected misses in boundedly many trials.
