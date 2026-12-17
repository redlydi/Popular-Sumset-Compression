import PSCCAxesConcrete
import Mathlib.MeasureTheory.Constructions.Pi

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

noncomputable def alignedFrequency (A : Set UnitTorus) : Measure UnitTorus :=
  ((volume : Measure UnitTorus) A)⁻¹ • (volume : Measure UnitTorus).restrict A

/-- Only the frequency is conditioned: the coordinate bias remains an
    independent uniform torus variable. -/
theorem conditionedAxis_factor (A : Set UnitTorus) :
    conditionedAxis (A ×ˢ Set.univ) =
      (alignedFrequency A).prod (volume : Measure UnitTorus) := by
  have one : (volume : Measure UnitTorus) Set.univ = 1 := by simp [AddCircle.measure_univ]
  unfold conditionedAxis unitTorusPairVolume alignedFrequency
  rw [Measure.prod_prod,one,mul_one,← Measure.prod_restrict,Measure.restrict_univ]
  ext s hs
  rw [Measure.smul_apply, Measure.prod_apply hs, Measure.prod_apply hs, lintegral_smul_measure]

theorem alignedFrequency_probability (A : Set UnitTorus) (hA : (volume : Measure UnitTorus) A ≠ 0) :
    IsProbabilityMeasure (alignedFrequency A) := by
  constructor
  apply axes_normalized_restrict_univ
  · exact hA
  · exact measure_ne_top _ _

/-- Reorder all independent frequency/bias pairs into the two independent
    torus vectors used in the paper. -/
theorem aligned_vectors_independent {d : ℕ} (A : Fin d → Set UnitTorus)
    (hA : ∀ i, (volume : Measure UnitTorus) (A i) ≠ 0) :
    MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow UnitTorus UnitTorus (Fin d))
      (Measure.pi fun i => conditionedAxis ((A i) ×ˢ Set.univ))
      ((Measure.pi fun i => alignedFrequency (A i)).prod
        (volume : Measure (Fin d → UnitTorus))) := by
  letI : ∀ i, IsProbabilityMeasure (alignedFrequency (A i)) := fun i =>
    alignedFrequency_probability (A i) (hA i)
  have he := measurePreserving_arrowProdEquivProdArrow UnitTorus UnitTorus (Fin d)
    (fun i => alignedFrequency (A i)) (fun _ => (volume : Measure UnitTorus))
  simpa only [conditionedAxis_factor,Measure.volume_eq_prod] using he

end PSCC
