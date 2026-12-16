import PSCCModelLift

namespace PSCC
open Finset
open scoped Pointwise

/-- Pull back a short-interval solution once for each pivot group.
    The number of groups, rather than the number of pieces, determines cost. -/
theorem pivot_models_cover (b : ℕ) (δ : ℝ) (δ0 : 0 < δ)
    (short : ShortIntervalCover b (δ/16)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A W J : Family) (pivot : ℤ → ℤ),
      (J.card:ℝ) ≤ 2/δ →
      (∀ s ∈ W, pivot s ∈ J) →
      (∀ j ∈ J, ∃ U ⊆ A, U.Nonempty ∧
        (∀ s ∈ W, pivot s = j → δ*(A.card:ℝ)/2 ≤ (partners U s).card) ∧
        10*(((U+U)-(U+U)).card:ℝ) ≤ (U.card:ℝ)*(Real.log U.card)^b) →
      ∃ V ⊆ A, (V.card:ℝ) ≤ K*Real.sqrt A.card ∧ ∀ s ∈ W, CoversSum V s := by
  classical
  have eq : δ/2/8 = δ/16 := by ring
  obtain ⟨K,hK,model⟩ :=
    bounded_growth_model_cover b (δ/2) (by positivity) (by rwa [eq])
  refine ⟨K*(2/δ),by positivity,?_⟩
  intro A W J pivot hJ cover groups
  have one (j : ℤ) (hj : j ∈ J) :
      ∃ V ⊆ A, (V.card:ℝ) ≤ K*Real.sqrt A.card ∧
      ∀ s ∈ W, pivot s = j → CoversSum V s := by
    obtain ⟨U,subU,hU,pop,small⟩ := groups j hj
    obtain ⟨V,subV,vc,covers⟩ := model U hU small
    have card : (U.card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card subU)
    refine ⟨V,subV.trans subU,vc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt card) hK.le),
      fun s hs he => covers s ?_⟩
    exact (by have HH := mul_le_mul_of_nonneg_left card (show 0 ≤ δ/2 by positivity)
              linarith only [HH,pop s hs he])
  have all (j : ℤ) : ∃ V ⊆ A, (V.card:ℝ) ≤ K*Real.sqrt A.card ∧
      (j ∈ J → ∀ s ∈ W, pivot s = j → CoversSum V s) := by
    by_cases hj : j ∈ J
    · obtain ⟨V,hV,cV,fV⟩ := one j hj
      exact ⟨V,hV,cV,fun _ => fV⟩
    · exact ⟨∅,empty_subset _,by simp [mul_nonneg hK.le],fun hh => (hj hh).elim⟩
  choose B hB cB fB using all
  let V := J.biUnion B
  have vc : (V.card:ℝ) ≤ ∑ j ∈ J, ((B j).card:ℝ) := by exact_mod_cast card_biUnion_le
  have tc : (∑ j ∈ J, ((B j).card:ℝ)) ≤ (J.card:ℝ)*(K*Real.sqrt A.card) := by
    exact (sum_le_sum (fun j _ => cB j)).trans_eq (by simp)
  refine ⟨V,?_,vc.trans (tc.trans ?_),?_⟩
  · intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact hB j hx
  · exact (mul_le_mul_of_nonneg_right hJ (by positivity)).trans_eq (by ring)
  · intro s hs
    have he := cover s hs
    exact coversSum_of_subset (fun x hx => mem_biUnion.mpr ⟨pivot s,he,hx⟩)
      (fB (pivot s) he s hs rfl)

end PSCC
