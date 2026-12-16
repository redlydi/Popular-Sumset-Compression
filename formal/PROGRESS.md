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
| §3, independent biases and repetition | `haar_bias_block_independence`, `haar_bias_expected_count`, `repeat_pushforward_cover_and_repair`, `repeat_cover_log_budget` | Instantiate on the actual measurable candidate-list experiment; bound the per-target failure and cost before repetition. |
| §4, short model | `short_model_exists`, `short_group_lift`, `weighted_pivot_packing`, `sparse_repair_dense_rows` | Sparse repairs, energy extraction and the remaining growth/grouping estimates. |
| §5, Fourier localization | `cyclic_spectral_span`, `phaseBohr_three_radii`, `finite_cyclic_localization`, `short_partner_card_cast`, `centered_period_add_card` | Discharge the asymptotic radius budgets and specialize the verified cyclic localization to the integer model. |
| §5, covering exceptions | `graph_high_degree_of_independent_bound`, `finite_many_hits_log`, `finite_neighbor_differences_hit`, `graph_cover_from_anchor_hits` | Assemble the rounds and verify the total cardinality bound. |
| §6, uniform exponent | `small_threshold_budget` | Complete the small-threshold construction and uniform parameter ledger. |

Run `lake build` and `lake env lean Audit.lean` in this directory.
The audit is evidence for the declarations it prints, not a proof of either
main proposition.
