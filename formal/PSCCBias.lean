import PSCC
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- An independent uniform Haar bias makes the translated target block
    independent of the preceding choices, even if its unshifted location
    varies with those choices. -/
theorem haar_bias_block_independence {Ω G : Type*}
    [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure Ω) (ν : Measure G) [SFinite ν] [ν.IsAddLeftInvariant]
    (base : Ω → G) (hb : Measurable base) (E : Set Ω) (C : Set G)
    (hE : MeasurableSet E) (hC : MeasurableSet C) :
    (μ.prod ν) {p : Ω × G | p.1 ∈ E ∧ base p.1+p.2 ∈ C} = ν C * μ E := by
  let B : Set (Ω × G) := {p | p.1 ∈ E ∧ base p.1+p.2 ∈ C}
  have bm : MeasurableSet B :=
    (hE.preimage measurable_fst).inter
      (hC.preimage ((hb.comp measurable_fst).add measurable_snd))
  change (μ.prod ν) B = ν C*μ E
  rw [Measure.prod_apply bm]
  have h (x : Ω) : ν (Prod.mk x ⁻¹' B) = E.indicator (fun _ => ν C) x := by
    by_cases hx : x ∈ E
    · have eq : Prod.mk x ⁻¹' B = (fun z => base x+z) ⁻¹' C := by
        ext z
        change (x ∈ E ∧ base x+z ∈ C) ↔ base x+z ∈ C
        simp [hx]
      rw [eq,measure_preimage_add,Set.indicator_of_mem hx]
    · have eq : Prod.mk x ⁻¹' B = ∅ := by
        ext z
        change (x ∈ E ∧ base x+z ∈ C) ↔ z ∈ (∅ : Set G)
        simp [hx]
      rw [eq,measure_empty,Set.indicator_of_not_mem hx]
  simp_rw [h]
  exact lintegral_indicator_const hE _

/-- For a fixed frequency vector, all candidate differences can share a
    single Haar bias: the expected selection count is exactly the sum of
    window volumes. -/
theorem haar_bias_expected_count {G ι : Type*}
    [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant]
    (Y : Finset ι) (base : ι → G) (V : ι → Set G)
    (hm : ∀ i ∈ Y, MeasurableSet (V i)) :
    (∫ z, ∑ i ∈ Y, ((fun z' => base i+z') ⁻¹' V i).indicator (fun _ => (1:ℝ)) z ∂ν) =
      ∑ i ∈ Y, ν.real (V i) := by
  have int (i : ι) (hi : i ∈ Y) :
      Integrable (((fun z' => base i+z') ⁻¹' V i).indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const 1).indicator ((hm i hi).preimage (measurable_const.add measurable_id))
  rw [integral_finset_sum Y int]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ν.real ((fun z => base i+z) ⁻¹' V i) := by
      have hpre : MeasurableSet ((fun z : G => base i+z) ⁻¹' V i) :=
        (hm i hi).preimage (measurable_const.add measurable_id)
      rw [integral_indicator hpre,setIntegral_const,smul_eq_mul,mul_one]
    _ = _ := by unfold Measure.real; rw [measure_preimage_add]

end PSCC
