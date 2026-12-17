import PSCCAlignment
import PSCCActualPlacement
import PSCCAlignmentBudget
import PSCCAxesFactor

namespace PSCC
open Finset MeasureTheory Filter
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

def axisAlignment {D : ℕ} (u : Fin D → ℤ)
    (θ : Fin D → UnitAddCircle) (q : ℝ) : Set UnitAddCircle :=
  {z | ∀ j, ‖(u j) • z-θ j‖ ≤ q}

theorem axisAlignment_measurable {D : ℕ} (u : Fin D → ℤ) (θ : Fin D → UnitAddCircle) (q : ℝ) :
    MeasurableSet (axisAlignment u θ q) := by
  let T (j : Fin D) : Set UnitAddCircle := {z | ‖(u j) • z-θ j‖ ≤ q}
  have eq : axisAlignment u θ q = ⋂ j, T j := by ext z; simp [axisAlignment,T]
  rw [eq]
  exact MeasurableSet.iInter fun j => measurableSet_le
    (((continuous_id.zsmul (u j)).sub continuous_const).norm.measurable) measurable_const

/-- The actual conditioning events for the frequency vector, with
    a positive, quantitative mass in every coordinate. -/
theorem grid_alignment_eventually (ε : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℕ, 0 < D → (D:ℝ) ≤ Real.log L / Real.log 2 →
      let d := ⌈Real.sqrt L⌉₊
      let R := ⌈Real.exp (L^(3/4:ℝ))⌉₊
      ∀ (i₀ : Fin d) (m : Fin d → ℕ),
      (∀ i, 2 ≤ m i ∧ Real.log (m i) ≤ 2*Real.sqrt L) →
      ∀ (u : Fin D → ℤ), shortIndependent (R:ℤ) u →
      let q := fun i : Fin d => 1/(100*(d:ℝ)*(D:ℝ)*(m i:ℝ))
      let E := fun i => axisAlignment u (fun j => (firstPhase i₀ m i j.val:UnitAddCircle)) (q i)
      (∀ i, MeasurableSet (E i)) ∧
      (∀ i, ENNReal.ofReal (Real.exp (-ε*L)) ≤ (volume : Measure UnitAddCircle) (E i)) ∧
      (∀ i, ∀ᵐ α ∂(alignedFrequency (E i)), α ∈ E i) := by
  filter_upwards [alignment_eventual_budget ε ε0] with L ev D D0 dlog
  intro d R i₀ m hm u hu q E
  have em (i : Fin d) : MeasurableSet (E i) := axisAlignment_measurable u _ _
  have ep (i : Fin d) : ENNReal.ofReal (Real.exp (-ε*L)) ≤ (volume : Measure UnitAddCircle) (E i) := by
    obtain ⟨q0,q1,R0,err,mass⟩ := ev D (m i) D0 dlog (hm i).1 (hm i).2
    have qR : 0 < q i*(R:ℝ) := mul_pos q0 (Nat.cast_pos.mpr R0)
    have hh := (div_le_iff₀ qR).mp err
    have sc : 4*(D:ℝ) ≤ (R:ℝ)*(q i)^(D+1) := by
      rw [pow_succ]
      nlinarith only [hh]
    have H := torus_alignment_half D R u (fun j => (firstPhase i₀ m i j.val:UnitAddCircle))
      (q i) q0 q1 R0 hu sc
    have HH : Real.exp (-ε*L) ≤ (volume : Measure UnitAddCircle).real (E i) := mass.trans H
    exact (ENNReal.ofReal_le_ofReal HH).trans_eq (ENNReal.ofReal_toReal
      (by have J : (volume : Measure UnitAddCircle) (E i) ≤ volume Set.univ :=
            measure_mono (Set.subset_univ _)
          exact ne_top_of_le_ne_top (by simp [AddCircle.measure_univ]) J))
  refine ⟨em,ep,?_⟩
  intro i
  rw [ae_iff]
  change (((volume : Measure UnitAddCircle) (E i))⁻¹ • (volume : Measure UnitAddCircle).restrict (E i)) (E i)ᶜ = 0
  rw [Measure.smul_apply, Measure.restrict_apply (em i).compl]
  simp

end PSCC
