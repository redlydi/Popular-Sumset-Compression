# Formalization checkpoint

Reference: research draft `research/proofs/pscc-III.tex` at
`2e6365602fba94dfa4927c5d1f5f7b2c1236dcc4`. `FixedThreshold` and
`UniformBound` in `PSCC.lean` are still propositions, not theorems.

| Draft step | Lean evidence | Remaining work |
|---|---|---|
| §2, common pattern | `paper_pattern_lemma`: actual indexed tuples, pruning, and the exponential distinct-failure bound | Instantiate at all levels of the recursive construction. |
| §2, merger | `merge_independent_step`, `treeCentre_mem_pruned`, `binary_budget` | Discharge the quantitative size and forbidden-offset budgets uniformly for the paper's parameters. |
| §3, frequency alignment | `torusTent_fourierCoeff`, `torus_alignment_measure`, `torus_alignment_half` | Verify the paper's asymptotic parameter substitutions and the simultaneous coordinate setup. |
| §3, candidate counts | `torus_coordinate_conditioned_failure`, `axes_product_failure_bound`, `axes_first_failure_bound`, `root_pattern_conditioned_failure` | Assemble the concrete sequence of conditioned axes, then prove the random block/root miss estimate with the independent target bias. |
| §3, common partner list | `torus_placement_base_window`, `torusBaseBox_volume_bound`, `window_measure_growth`, `shared_window_cover`, `shared_second_list_budget` | Assemble geometry, first-list cardinality, second-list expectation, repetition and final repairs into the local lemma. |
| §3, independent biases and repetition | `haar_bias_block_independence`, `rootWeight_choose_bad`, `rootChoice_measurable`, `repeat_pushforward_cover_and_repair` | Compose measurable root selection with the aligned coordinates, concrete block and partner lists, then bound failure and cost before repetition. |
| §4, short model | `short_model_exists`, `short_group_lift`, `weighted_pivot_packing`, `sparse_repair_dense_rows`, `energy_extract_heavy`, `energy_extract_bsg_piece` | Assemble sparse repairs and the remaining growth/grouping estimates. |
| §5, Fourier localization | `cyclic_spectral_span`, `phaseBohr_three_radii`, `finite_cyclic_localization`, `finite_integer_localization`, `short_interval_localization` | Apply the local covering lemma to the verified integer survivor windows. |
| §5, covering exceptions | `graph_high_degree_of_independent_bound`, `finite_many_hits_log`, `finite_neighbor_differences_hit`, `graph_exceptional_cover_finite` | Substitute the asymptotic graph-round budgets to obtain the total √n cost. |
| §6, uniform exponent | `small_threshold_budget` | Complete the small-threshold construction and uniform parameter ledger. |

Run `lake build` and `lake env lean Audit.lean` in this directory.
The audit is evidence for the declarations it prints, not a proof of either
main proposition.
