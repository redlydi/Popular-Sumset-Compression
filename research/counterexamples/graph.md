# REFUTED • Proper edge coloring alone implies square-root compression

Take N vertices per side and m=floor(N^(3/4)) independent uniform
permutation matchings. Remove edges already used in earlier matchings.
This yields a simple properly colored graph. With high probability every
color retains ≥N/2 edges: conditional on the past, at most m entries
per row are forbidden. For l=ceil(N/2), the probability of hitting l
forbidden entries is ≤binom(N,l)m^l/(N(N−1)...(N−l+1))
≤2^N(2m/N)^l. Sum over m.

For fixed vertex subset of size ≤b=floor(√(N log N)/5), the probability
one original matching misses it is ≥(1−b/(N−b))^b≥N^(−1/10) for large
N, by exposing images of its left vertices, then using log(1−x)≥−2x
for small x. Thus the probability any such set hits all colors is at
most (2N)^(b+1) exp(−m N^(−1/10))=o(1). Deletions cannot help.
This proves an order-sharp logarithmic obstruction for abstract
matchings. No integer realization is claimed. In an arithmetic coloring
every even cycle has alternating sum of labels zero by cancellation.
Independent permutations did not enforce these equations.
