# PROVEN • Extremal constants (natural logs)

Use Ivan Blondin's ordered convention, n positive. Put
a=4/π−1, b=2+4/π, t=(√(1+4ab)−1)/(2b), K=(1−t²)^(-1/2).
For each fixed 0<δ<1 we obtain

    liminf fδ(n)/√n ≥ K · max_{δ≤p≤1} 2√(p−δ)/p,
    limsup fδ(n)/√(n log n) ≤ 1/√δ.

The maximum equals 1/√δ for δ≤1/2 and 2√(1−δ) otherwise
(differentiate the square). These improve the constants in conjecture.tex,
without changing either exponent of n or the logarithm.

## Two frequencies, including intervals far from the origin

Suppose B+B contains L consecutive integers centered at c. Write m=|B|.
At most m target sums have diagonal witnesses. All others have at least
two ordered representations. If m/√L is unbounded we may restrict to
any subsequence where it is bounded when proving a liminf.
For independent uniform X,Y on B the law of X+Y thus contains a
submeasure of mass w=2(L−d)/m² uniform over the non-diagonal targets
(where d≤m counts targets admitting a diagonal). This distribution
after normalization differs from the uniform interval by o(1) in total
variation as L→∞. Pass to a subsequence where e=1−w converges to E.

Set u=π/L, z_j=E_X exp(iju(X−c/2)). By independence z_j² is the
centered transform of the sum. The interval transforms at j=1,2
converge to 2/π and 0 respectively by integration over [−1/2,1/2].
The residual measure has transform bounded by e. Hence

    Re(z_1²) ≥ (1−e)2/π−e−o(1),   |z_2|² ≤ e+o(1).
    Re z_2 = 2 E_X cos²(u(X−c/2))−1
           ≥ 2(Re z_1)²−1 ≥ 2 Re(z_1²)−1.

Thus √E ≥ a−bE, so E≥t². Since w=2L/m²+o(1), m≥(K−o(1))√(2L).
No support bound on B or symmetry of B was used.

## Making a long popular interval

Take N=floor(n/p), p>δ. Choose a uniform n-subset of [1,N].
For each s with h ordered ambient representations, expected multiplicity
is h p²+O(1) by the two-point inclusion probability n(n−1)/(N(N−1)).
Reveal a random ordered sample without replacement. Conditional completions
for two choices at one step couple by transposing those values. One swap
changes the count by at most four, so the Doob increments are bounded by
four. Azuma and a union bound over 2N sums give simultaneous deviations
≤n^(2/3) with probability tending to one.
Consequently all sums with h≥(δn+2n^(2/3))/p² are popular, an interval
of length L=2n(p−δ)/p²+o(n) by the triangular ambient counts.
Apply the previous result. For p=1 the counts are deterministic.

## Upper bound via less sampling, more repairs

Let M=|Pδ|≤n/δ. Independently retain with probability q in [0,1].
Each color has ≥(δn−1)/2 disjoint nonloop edges by reflection.
Add both endpoints of one representation per missed color (loops allowed).
The expected final cost is at most

    nq + 2M exp(−q²(δn−1)/2).

Take q=√(log n/(δn−1)) for sufficiently large n. Repairs cost at most
2√n/δ in expectation. This proves the claimed limsup.
More generally if M≤√n use direct repair. Otherwise take
q²=2 log(M/√n)/(δn−1) for large n, giving cost
nq+2√n. Since Mδ²n²≤Σ r_A², energy Oδ(n^(5/2)) suffices for PSCC.
