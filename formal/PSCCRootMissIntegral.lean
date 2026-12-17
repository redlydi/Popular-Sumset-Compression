import PSCCRootSeed
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace PSCC
open Finset MeasureTheory

/-- Average the pointwise uniform-root estimate over an arbitrary shared
    coordinate law. This is what allows coordinate failures to be paid
    separately from bad-root incidences. -/
theorem rootMiss_average_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Family) (candidate : Ω → ↥X.powerset) (bad : Family)
    (q a b : ℝ) (q0 : 0 < q)
    (measMiss : Integrable (fun z => ∑ seed, rootWeight X seed *
      rootMiss X seed (candidate z) bad) μ)
    (measCount : Integrable (fun z => (((candidate z).val∩bad).card:ℝ)) μ)
    (smallMeas : MeasurableSet {z | ((candidate z).val.card:ℝ) < q})
    (small : μ.real {z | ((candidate z).val.card:ℝ) < q} ≤ a)
    (meanBad : (∫ z, (((candidate z).val∩bad).card:ℝ) ∂μ) ≤ b*q) :
    (∫ z, ∑ seed, rootWeight X seed * rootMiss X seed (candidate z) bad ∂μ) ≤ a+b := by
  classical
  let L : Set Ω := {z | ((candidate z).val.card:ℝ) < q}
  let l := L.indicator (fun _ => (1:ℝ))
  let C (z : Ω) : ℝ := ((candidate z).val∩bad).card
  have intL : Integrable l μ := (integrable_const 1).indicator smallMeas
  have intC : Integrable (fun z => C z/q) μ := measCount.div_const q
  have H := integral_mono measMiss (intL.add intC) (fun z => by
    simpa [C,l,L,Set.indicator_apply] using rootMiss_conditional_bound X (candidate z) bad q q0)
  change _ ≤ ∫ z, l z + C z/q ∂μ at H
  rw [integral_add intL intC,integral_div] at H
  have low : (∫ z, l z ∂μ) = μ.real L := by
    exact (integral_indicator_const (μ := μ) (1:ℝ) (s := L) smallMeas).trans
      (by simp [Measure.real,L])
  rw [low] at H
  exact H.trans (add_le_add small ((div_le_iff₀ q0).mpr meanBad))

end PSCC
