import PSCCSecondList
import PSCCBias

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

theorem windowedDifferences_integral_card {G : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant]
    (ψ : ℤ → G) (Y : Family) (V : Set G) (hv : MeasurableSet V) :
    (∫ z, ((windowedDifferences ψ z Y V).card:ℝ) ∂ν) = (Y.card:ℝ)*ν.real V := by
  classical
  have H := haar_bias_expected_count ν Y ψ (fun _ => V) (fun _ _ => hv)
  have he (z : G) : ((windowedDifferences ψ z Y V).card:ℝ) =
      ∑ y ∈ Y, ((fun z' => ψ y+z') ⁻¹' V).indicator (fun _ => (1:ℝ)) z := by
    unfold windowedDifferences
    simp_rw [Set.indicator_apply,Set.mem_preimage]
    rw [sum_boole]
  simpa only [← he,sum_const,nsmul_eq_mul] using H

theorem windowedDifferences_integrable {G : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [IsFiniteMeasure ν]
    (ψ : ℤ → G) (Y : Family) (V : Set G) (hv : MeasurableSet V) :
    Integrable (fun z => ((windowedDifferences ψ z Y V).card:ℝ)) ν := by
  classical
  have int (i : ℤ) (_hi : i ∈ Y) :
      Integrable (((fun z' => ψ i+z') ⁻¹' V).indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const 1).indicator (hv.preimage (measurable_const.add measurable_id))
  have he (z : G) : ((windowedDifferences ψ z Y V).card:ℝ) =
      ∑ y ∈ Y, ((fun z' => ψ y+z') ⁻¹' V).indicator (fun _ => (1:ℝ)) z := by
    unfold windowedDifferences
    simp_rw [Set.indicator_apply,Set.mem_preimage]
    rw [sum_boole]
  simp_rw [he]
  exact integrable_finset_sum _ int

/-- The window-sum expected bound is valid for one common bias, without
    independence between the partner differences. -/
theorem sharedPartnerList_mean_bound {G : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant] (ψ : ℤ → G)
    (A : Family) (Y T : ℕ → Family) (V : ℕ → Set G) (D : ℕ)
    (hv : ∀ j ≤ D, MeasurableSet (V j))
    (meas : AEStronglyMeasurable (fun z => ((sharedPartnerList ψ z A Y T V D).card:ℝ)) ν) :
    (∫ z, ((sharedPartnerList ψ z A Y T V D).card:ℝ) ∂ν) ≤
      ∑ j ∈ range (D+1), (Y j).card*ν.real (V j) := by
  classical
  let L (z : G) := sharedPartnerList ψ z A Y T V D
  have sub (z : G) : L z ⊆ A := by
    intro b hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact (pickPartners_spec A _ (T j)).1 hj
  have intL : Integrable (fun z => ((L z).card:ℝ)) ν := by
    refine (integrable_const (A.card:ℝ)).mono' meas ?_
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (card_le_card (sub z))
  have point (z : G) : ((L z).card:ℝ) ≤
      ∑ j ∈ range (D+1), ((windowedDifferences ψ z (Y j) (V j)).card:ℝ) := by
    exact_mod_cast card_biUnion_le.trans
      (sum_le_sum fun j _ => (pickPartners_spec A _ (T j)).2.1)
  have each (j : ℕ) (hj : j ∈ range (D+1)) :
      Integrable (fun z => ((windowedDifferences ψ z (Y j) (V j)).card:ℝ)) ν :=
    windowedDifferences_integrable ν ψ (Y j) (V j) (hv j (by have := mem_range.mp hj; omega))
  have H := integral_mono intL (integrable_finset_sum _ each) point
  rw [integral_finset_sum _ each] at H
  refine H.trans_eq (sum_congr rfl fun j hj => ?_)
  exact windowedDifferences_integral_card ν ψ (Y j) (V j) (hv j (by have := mem_range.mp hj; omega))

end PSCC
