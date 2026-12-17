# Formalization checkpoint

Reference: research draft [`research/proofs/pscc-III.tex`](../research/proofs/pscc-III.tex)
at `2e6365602fba94dfa4927c5d1f5f7b2c1236dcc4`.

Both theorem statements in the draft are proved end to end:

- [`PSCC.pscc_fixed_threshold_proved : PSCC.FixedThreshold`](PSCCFixedProof.lean):
  For every fixed `0 < δ < 1` and every nonempty finite set `A ⊆ ℤ`,
  there is `B ⊆ A` of size at most `Cδ √|A|` with
  every `δ`-popular sum in `B+B`.
- [`PSCC.pscc_uniform_bound_proved : PSCC.UniformBound`](PSCCUniformProof.lean):
  One absolute `C` works with `|B| ≤ C δ⁻⁵ √|A|` simultaneously
  for all `0 < δ < 1` and all nonempty finite sets `A`.

The exact statements are in [`PSCC.lean`](PSCC.lean). Popularity counts
ordered representations, including pairs with equal summands.

| Draft section | Lean evidence |
|---|---|
| §§2–3: patterns, mergers, and placement | `paper_pattern_lemma`, `paper_tree_construct_fixed_eventually`, `paper_fixed_root_placement_law`, `paper_local_placement_trial` |
| §4: exceptional repairs, pivot groups, and short integer models | `section4_cleanup`, `section4_piece_parameters_400`, `fixed_threshold_of_local_cover` |
| §5: Fourier localization and exceptional graphs | `short_interval_localization`, `short_exceptional_graph_cover`, `short_interval_cover_of_local` |
| §6: small threshold | `bernoulli_small_threshold`: direct sampling and repair at `log(n)·δ⁹ ≤ 1` |
| §6: uniform reductions | `section4_uniform_cleanup`, `section4_uniform_model_groups`, `uniform_short_interval_localization`, `uniform_short_exceptional_graph_cover` |
| §6: uniform placement and final cost | `paper_local_uniform_placement_trial`, `paper_uniform_repeat_numeric`, `paper_uniform_short_interval_cover`, `pscc_uniform_large_threshold_proved` |

Run `lake build` and `lake env lean Audit.lean` in this directory.
The final declarations use only Lean's standard axioms `propext`,
`Classical.choice`, and `Quot.sound`. The axiom audit checks that exact
dependency list for both theorem statements and for the uniform
large-threshold theorem.
