# UNKNOWN • What remains

A necessary and sufficient intermediate target for PSCC is to cover
all but Oδ(√n) colors at Oδ(√n) cost: add two endpoints per miss.
A more structural sufficient condition is the anchor criterion in
../proofs/reflections.md. Neither direction of the following research
strategy is established for arbitrary A:

1. Partition the targets into families admitting translated rectangles
   C+U with total side sizes Oδ(√n) and many good anchors per assigned
   pair. Dense edge extraction alone can discard entire colors, so a
   BSG argument needs explicit accounting of lost colors.
2. Bound the total cost of hitting the good sets, perhaps reassigning
   pairs after partial coverage. Ordinary independent trials pay log n.
   A universal VC bound on translates alone is false: take points
   1,...,d and for each subset put its copy in a separate block with
   offset a distinct multiple of 2d. Translating back shatters the points.
   This example does not refute adaptive assignment.

Disjoint components with no cross contributions to the targets and
one component supplying ≥δn representations per target reduce to at
most 1/δ relevant components, each of size ≥δn. This does not treat
targets with representations spread across components.
