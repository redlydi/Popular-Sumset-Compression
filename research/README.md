# Popular Sumset Compression • research map

## Session II • Strict majority and the remaining barrier

**PROVEN in this branch** for every fixed 1/2<δ<1 and every finite
integer set A. **UNKNOWN** for the full conjecture. These are written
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

## Session I • Original results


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
