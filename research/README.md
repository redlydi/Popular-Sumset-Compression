# Popular Sumset Compression • research map

## Session III • All positive thresholds

**Proved and formally verified in Lean 4.** For every finite integer set A of size n≥1
and every 0<δ<1, the paper gives B⊆A with

    |B| ≤ C δ^(−5) √n,       Pδ(A) ⊆ B+B

for an absolute C. The representation counts are ordered, including
the diagonal. As in earlier sessions, PROVEN in the
[registry](registry.json) means a written proof in this branch.
Both Session III theorems are now formally verified: [Lean proof](../formal/PSCCUniformProof.lean) · [verification notes](../formal/PROGRESS.md) · [passing Lean CI #46](https://github.com/redlydi/Popular-Sumset-Compression/actions/runs/49924695741). Independent peer review and priority are not claimed.

- [Standalone paper, Theorems 1 and 4](proofs/pscc-III.tex)
- [Отчёт на русском](reports/session-III.md)
- [Strict-majority audit](reports/majority-audit.md)
- [Literature check](literature/third-session.md)

Compile the paper twice with pdflatex from the proofs directory.
The proof of the local theorem is in Sections 2–3. Section 4 retains
threshold δ/8 using two successive intersections of component families.
Section 5 proves the required localization in a short interval by Fourier
analysis. Section 6 tracks all losses for varying thresholds.

For the first version at fixed δ read [linear neighborhoods](proofs/linear-neighborhoods.md)
and [hierarchical patterns](proofs/hierarchical-templates.md). This route
uses [endpoint smoothing](proofs/endpoint-smoothing.md) and a different
schedule of pattern lengths. Both routes use shared partners for failed
differences and avoid the universal marginal condition.

### Finite checks

Run from the experiments directory under Python 3.12.

```sh
python3 hierarchy.py | diff -u hierarchy-results.json -
python3 phase_and_budget.py | diff -u phase-results.json -
```

[Tree checks](experiments/hierarchy.py) include a fixed grid with empty
blocks. [Phase checks](experiments/phase_and_budget.py) include infeasible
phases when a short integer relation is allowed. These controls are
explained in the report.

### Work already present at 732488cb

[Half threshold](proofs/half-endpoint.md) ·
[Fourier smoothing](proofs/fourier-smoothing.md) ·
[Improved half bound](proofs/half-optimized.md) ·
[General iterated-log bound](proofs/torus-templates.md) ·
[Limits of component transfer](counterexamples/component-transfer.md)

## Session II • Strict majority (historical status)

**PROVEN in this branch** for every fixed 1/2<δ<1 and every finite
integer set A. The full conjecture was open at the end of Session II. These are written
arguments awaiting independent review. No Lean verification is claimed.

[Отчёт на русском](reports/session-II.md) · [Registry](registry.json) · [References](literature/second-session.md)

### Proof route

1. [Localize the remaining targets](proofs/majority-structure.md).
2. [Construct common almost periods and play the capped minimax game](proofs/majority-minimax.md).
3. [Use the priority charts and binary split](proofs/linear-density.md).
4. [Repair bad indices recursively](proofs/adaptive-grid.md).

The geometric file first proves a weaker threshold. Only its chart
construction enters step 3. [Smoothed anchors](proofs/smoothed-anchors.md)
record the intermediate result above 4/5.

### All thresholds

- [Reduction to an interval of length N times a fixed power of log(2N)](proofs/interval-reduction.md)
- [Obstruction to universal marginal grids at or below half](counterexamples/grid-barrier.md)

### Reproduce the checks

From research/experiments run python3 on [majority.py](experiments/majority.py),
[stress.py](experiments/stress.py) and [grid_demo.py](experiments/grid_demo.py).
Compare stdout with [majority-results.json](experiments/majority-results.json),
[stress-results.txt](experiments/stress-results.txt) and [grid-results.json](experiments/grid-results.json).

## Session I • Original results (historical status)


For the initial work see the [session report](reports/session.md). Status refers to the written arguments here, without external peer review or formal certification.

- **UNKNOWN** [PSCC](reports/session.md)
- **PROVEN** [endpoint constants](proofs/bounds.md)
- **PROVEN** [random interior](proofs/random.md)
- **PROVEN** [bounded lift multiplicity](proofs/digits.md)
- **PROVEN** [power saving](proofs/reflections.md)
- **CONDITIONAL** [linear anchor criterion application](open-problems/bridge.md)
- **REFUTED** [unconditional heavy lift](counterexamples/carries.md)
- **REFUTED** [proper coloring suffices](counterexamples/graph.md)
- **COMPUTATIONALLY VERIFIED** [finite tests](experiments/results.json)
- **UNKNOWN** [priority](literature/sources.md)

[Reproduction script](experiments/check.py) · [Machine-readable registry](registry.json)
