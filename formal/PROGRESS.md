# Formalization checkpoint

Reference: research draft `research/proofs/pscc-III.tex` at
`2e6365602fba94dfa4927c5d1f5f7b2c1236dcc4`. `FixedThreshold` and
`UniformBound` in `PSCC.lean` are still propositions, not theorems.

| Draft step | Lean evidence | Remaining work |
|---|---|---|
| §2, common pattern | `paper_pattern_lemma`: actual indexed tuples, pruning, and the exponential distinct-failure bound | Instantiate at all levels of the recursive construction. |
| §2, merger | `paper_tree_construct`, `treeCentre_mem_pruned`, `binary_budget` | Discharge the quantitative size and forbidden-offset budgets for the paper’s parameters. |
| §3, frequency alignment | `torusTent_fourierCoeff`, `torus_alignment_measure`, `torus_alignment_half` | Verify the paper's asymptotic parameter substitutions and the simultaneous coordinate setup. |
| §3, candidate counts | `torus_candidate_axis_failure`, `torus_candidate_prefix_mean`, `root_pattern_conditioned_failure` | Combine the actual conditioned coordinate sequence with block choice, selected root, and independent target bias. |
| §3, common partner list | `torus_placement_base_window`, `torusBaseBox_volume_bound`, `window_measure_growth`, `shared_window_cover`, `firstList_card`, `shared_second_list_budget` | Assemble geometry, first-list cardinality, second-list expectation, repetition and final repairs into the local lemma. |
| §3, independent biases and repetition | `haar_bias_block_independence`, `rootWeight_choose_bad`, `rootChoice_measurable`, `repeat_pushforward_cover_and_repair` | Compose measurable root selection with the aligned coordinates, concrete block and partner lists, then bound failure and cost before repetition. |
| §4, short model | `short_model_exists`, `short_group_lift`, `weighted_pivot_packing`, `sparse_repair_dense_rows`, `energy_extract_bsg_piece`, `energy_greedy_partition`, `residual_popular_difference_pool` | `fixed_threshold_of_local_cover` combines the checked §4–5 reductions, leaving only the §2–3 local covering lemma for the fixed-threshold result. |
| §5, Fourier localization | `cyclic_spectral_span`, `phaseBohr_three_radii`, `finite_cyclic_localization`, `finite_integer_localization`, `short_interval_localization` | `short_interval_cover_of_local` applies the local covering lemma as its sole unproved input. |
| §5, covering exceptions | `graph_high_degree_of_independent_bound`, `finite_many_hits_log`, `finite_neighbor_differences_hit`, `short_exceptional_graph_cover` | The two verified exception covers cost O(√n); no remaining exception-payment premise. |
| §6, uniform exponent | `bernoulli_small_threshold`: the actual subset and repair with constant 6 at log(n)·δ⁹ ≤ 1 | Verify the separate large-threshold uniform parameter ledger. |

Run `lake build` and `lake env lean Audit.lean` in this directory.
The audit is evidence for the declarations it prints, not a proof of either
main proposition.
