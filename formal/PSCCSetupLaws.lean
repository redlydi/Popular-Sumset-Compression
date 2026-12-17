import PSCCLocalInputs
import PSCCCandidateVolume

namespace PSCC
open Finset MeasureTheory Filter
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

namespace PaperTrialSetup
variable {A C S Q : Family} {n K η : ℝ} (data : PaperTrialSetup A C S Q n K η)

noncomputable def M : ℝ := ∏ i, (data.m i:ℝ)
noncomputable def r (i : Fin data.d) : ℝ :=
  (1/(data.m i:ℝ))/(100*(data.d:ℝ))
noncomputable def q (i : Fin data.d) : ℝ :=
  1/(100*(data.d:ℝ)*(data.D:ℝ)*(data.m i:ℝ))
noncomputable def Pmass : ℝ := Real.exp (-(1/100:ℝ)*Real.log n)

def alignSet (i : Fin data.d) : Set UnitAddCircle :=
  axisAlignment (fun j : Fin data.D => data.u j.val)
    (fun j => (firstPhase data.i₀ data.m i j.val:UnitAddCircle)) (data.q i)

noncomputable def law : Measure (Fin data.d → UnitAddCircle) :=
  Measure.pi (fun i => alignedFrequency (data.alignSet i))

theorem law_prob : IsProbabilityMeasure data.law := by
  letI (i : Fin data.d) : IsProbabilityMeasure (alignedFrequency (data.alignSet i)) :=
    alignedFrequency_probability _ (ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (data.alignMass i)))
  unfold law
  infer_instance

theorem law_alignment :
    ∀ᵐ α ∂data.law, ∀ i, ∀ j < data.D,
      ‖data.u j • α i-((firstPhase data.i₀ data.m i j:ℝ):UnitAddCircle)‖ ≤ data.q i := by
  letI (i : Fin data.d) : IsProbabilityMeasure (alignedFrequency (data.alignSet i)) :=
    alignedFrequency_probability _ (ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (data.alignMass i)))
  have H (i : Fin data.d) : ∀ᵐ α ∂data.law, α i ∈ data.alignSet i :=
    (Measure.tendsto_eval_ae_ae (μ := fun j => alignedFrequency (data.alignSet j)) (i:=i)).eventually (data.alignAE i)
  filter_upwards [eventually_all.mpr H] with α hα i j hj
  exact hα i ⟨j,hj⟩

theorem q0 (i : Fin data.d) : 0 ≤ data.q i := by unfold q; positivity

theorem qSum (i : Fin data.d) : (data.D:ℝ)*data.q i ≤ data.r i := by
  have hD : 0 < (data.D:ℝ) := Nat.cast_pos.mpr data.Dpos
  have hd : 0 < (data.d:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt data.i₀.isLt)
  have hm : 0 < (data.m i:ℝ) := Nat.cast_pos.mpr (by have := data.side i; omega)
  apply le_of_eq
  unfold q r
  field_simp [hD.ne',hd.ne',hm.ne']
  ring

theorem box_budget (i : Fin data.d) :
    0 ≤ 1/(data.m i:ℝ)+4*data.r i ∧ 1/(data.m i:ℝ)+4*data.r i ≤ 1 := by
  let w : ℝ := 1/data.m i
  have w0 : 0 ≤ w := by unfold w; positivity
  have d1 : (1:ℝ) ≤ data.d := by exact_mod_cast (Nat.zero_lt_of_lt data.i₀.isLt)
  have mm : (2:ℝ) ≤ data.m i := by exact_mod_cast data.side i
  have ww : w ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) mm
  have rr : data.r i ≤ w/100 :=
    div_le_div_of_nonneg_left w0 (by norm_num) (by linarith only [d1])
  exact ⟨by unfold r; positivity,by change w+4*data.r i ≤ _; linarith only [ww,rr]⟩

theorem exact_candidate_mass (v : Fin data.d → ℝ) :
    (∀ i, 0 < data.r i ∧ data.r i ≤ 1) ∧
    (∏ i, data.r i) = 1/(data.M*(100*(data.d:ℝ))^data.d) ∧
    (volume : Measure (Fin data.d → UnitAddCircle)) (torusCandidateBox v data.r) =
      ENNReal.ofReal (1/(data.M*(100*(data.d:ℝ))^data.d)) :=
  paper_candidate_box_volume (Nat.zero_lt_of_lt data.i₀.isLt) data.m data.side v

end PaperTrialSetup
end PSCC
