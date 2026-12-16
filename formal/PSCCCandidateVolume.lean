import PSCCActualCount

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

theorem paper_candidate_box_volume {d : ℕ} (d0 : 0 < d)
    (m : Fin d → ℕ) (hm : ∀ i, 2 ≤ m i) (v : Fin d → ℝ) :
    let r : Fin d → ℝ := fun i => (1/(m i:ℝ))/(100*(d:ℝ))
    let M : ℝ := ∏ i, (m i:ℝ)
    let p : ℝ := 1/(M*(100*(d:ℝ))^d)
    (∀ i, 0 < r i ∧ r i ≤ 1) ∧ (∏ i, r i) = p ∧
      (volume : Measure (Fin d → UnitAddCircle)) (torusCandidateBox v r) = ENNReal.ofReal p := by
  intro r M p
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr d0
  have d1 : 1 ≤ (d:ℝ) := by exact_mod_cast d0
  have rp (i : Fin d) : 0 < r i := by
    have mp : 0 < (m i:ℝ) := Nat.cast_pos.mpr (by have := hm i; omega)
    dsimp [r]; positivity
  have r1 (i : Fin d) : r i ≤ 1 := by
    have mh : 1 ≤ (m i:ℝ) := by exact_mod_cast (show 1 ≤ m i from by have := hm i; omega)
    exact (div_le_self (by positivity) (show (1:ℝ) ≤ 100*d by linarith)).trans
      ((div_le_one (by positivity)).mpr mh)
  have he : (∏ i, r i) = p := by
    unfold r p M
    rw [prod_div_distrib]
    simp [prod_inv_distrib,div_eq_mul_inv,mul_comm]
  refine ⟨fun i => ⟨rp i,r1 i⟩,he,?_⟩
  rw [torusCandidateBox_volume _ _ r1,← ENNReal.ofReal_prod_of_nonneg (fun i _ => (rp i).le),he]

end PSCC
