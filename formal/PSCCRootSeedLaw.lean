import PSCCRootSeed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable def rootSeedLaw (X : Family) : @Measure (RootSeed X) ⊤ := by
  letI : MeasurableSpace (RootSeed X) := ⊤
  exact Measure.sum fun seed : RootSeed X => ENNReal.ofReal (rootWeight X seed) • Measure.dirac seed

theorem rootSeedLaw_atom (X : Family) (seed : RootSeed X) :
    (rootSeedLaw X) {seed} = ENNReal.ofReal (rootWeight X seed) := by
  classical
  letI : MeasurableSpace (RootSeed X) := ⊤
  letI : MeasurableSingletonClass (RootSeed X) := ⟨fun _ => trivial⟩
  have H (z : RootSeed X) :
      (ENNReal.ofReal (rootWeight X z) • Measure.dirac z : Measure (RootSeed X)) {seed} =
        if z=seed then ENNReal.ofReal (rootWeight X z) else 0 := by
    rw [Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
    simp [Set.indicator]
  rw [rootSeedLaw,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  simp_rw [H]
  simp

theorem rootSeedLaw_probability (X : Family) : @IsProbabilityMeasure (RootSeed X) ⊤ (rootSeedLaw X) := by
  classical
  letI : MeasurableSpace (RootSeed X) := ⊤
  letI : MeasurableSingletonClass (RootSeed X) := ⟨fun _ => trivial⟩
  constructor
  unfold rootSeedLaw
  rw [Measure.sum_apply _ MeasurableSet.univ,tsum_fintype]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => rootWeight_nonneg X z),rootWeight_sum]
  norm_num

theorem rootSeedLaw_integral (X : Family) (F : RootSeed X → ℝ) :
    letI : MeasurableSpace (RootSeed X) := ⊤
    (∫ z, F z ∂rootSeedLaw X) = ∑ z, rootWeight X z*F z := by
  classical
  letI : MeasurableSpace (RootSeed X) := ⊤
  letI : MeasurableSingletonClass (RootSeed X) := ⟨fun _ => trivial⟩
  letI : IsProbabilityMeasure (rootSeedLaw X) := rootSeedLaw_probability X
  have inte : Integrable F (rootSeedLaw X) := by
    refine (integrable_const (∑ z, ‖F z‖)).mono' (measurable_of_countable F).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => single_le_sum (fun y _ => norm_nonneg (F y)) (mem_univ z)
  rw [integral_fintype F inte]
  refine sum_congr rfl fun z _ => ?_
  rw [Measure.real,rootSeedLaw_atom,ENNReal.toReal_ofReal (rootWeight_nonneg X z)]
  rfl

end PSCC
