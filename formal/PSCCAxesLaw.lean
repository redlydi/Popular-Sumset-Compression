import PSCCAxesConcrete
import Mathlib.MeasureTheory.Constructions.Pi

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

universe u

/-- Identify the recursively revealed coordinates with the finite
    product representation used by the torus geometry. -/
noncomputable def axisTupleEquiv {Γ : Type u} [MeasurableSpace Γ] :
    (d : ℕ) → AxisHistory Γ d ≃ᵐ (Fin d → Γ)
  | 0 => by
    change PUnit ≃ᵐ (Fin 0 → Γ)
    exact MeasurableEquiv.ofUniqueOfUnique _ _
  | d+1 =>
      ((axisTupleEquiv d).prodCongr (MeasurableEquiv.refl Γ)).trans
        ((MeasurableEquiv.prodComm : (Fin d → Γ) × Γ ≃ᵐ Γ × (Fin d → Γ)).trans
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Γ) (Fin.last d)).symm)

theorem axisTupleEquiv_preserving {Γ : Type u} [MeasurableSpace Γ]
    (ν : ℕ → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)] (d : ℕ) :
    MeasurePreserving (axisTupleEquiv d) (axisLaw ν d) (Measure.pi fun i : Fin d => ν i.val) := by
  induction d with
  | zero =>
    let e := (axisTupleEquiv (Γ:=Γ) 0)
    haveI : IsProbabilityMeasure (axisLaw ν 0) := axisLaw_probability ν 0
    haveI : IsProbabilityMeasure (Measure.map e (axisLaw ν 0)) := isProbabilityMeasure_map e.measurable.aemeasurable
    refine ⟨e.measurable,?_⟩
    ext s hs
    by_cases h : s.Nonempty
    · rw [h.eq_univ,measure_univ,measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty,measure_empty]
  | succ d ih =>
    letI : IsProbabilityMeasure (axisLaw ν d) := axisLaw_probability ν d
    let tail := Measure.pi fun i : Fin d => ν i.val
    have tailP : IsProbabilityMeasure tail := by dsimp [tail]; infer_instance
    let νd : Measure Γ := ν d
    haveI : IsProbabilityMeasure νd := by dsimp [νd]; infer_instance
    have h := ih.prod (MeasurePreserving.id νd)
    have H := Measure.measurePreserving_swap (μ:=tail) (ν:=νd)
    have u := measurePreserving_piFinSuccAbove (fun i : Fin (d+1) => ν i.val) (Fin.last d)
    have ue : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => Γ) (Fin.last d))
        (Measure.pi fun i : Fin (d+1) => ν i.val) (νd.prod tail) := by
      simpa [νd,tail] using u
    exact (ue.symm _).comp (H.comp h)

theorem axisTupleEquiv_apply_succ {Γ : Type u} [MeasurableSpace Γ]
    (d : ℕ) (h : AxisHistory Γ d) (t : Γ) (i : Fin d) :
    axisTupleEquiv (d+1) (h,t) i.castSucc = axisTupleEquiv d h i := by
  simp [axisTupleEquiv, MeasurableEquiv.piFinSuccAbove]; rfl

theorem axisTupleEquiv_apply_last {Γ : Type u} [MeasurableSpace Γ]
    (d : ℕ) (h : AxisHistory Γ d) (t : Γ) :
    axisTupleEquiv (d+1) (h,t) (Fin.last d) = t := by
  simp [axisTupleEquiv, MeasurableEquiv.piFinSuccAbove]; rfl

theorem axisCandidates_tuple {Γ : Type u} [MeasurableSpace Γ] (X : Family)
    (test : ℕ → ℤ → Set Γ) (d : ℕ) (h : AxisHistory Γ d) :
    x ∈ axisCandidates X test d h ↔
      x ∈ X ∧ ∀ i : Fin d, axisTupleEquiv d h i ∈ test i.val x := by
  classical
  induction d with
  | zero => simp [axisCandidates]
  | succ d ih =>
    change AxisHistory Γ d × Γ at h
    obtain ⟨h,t⟩ := h
    rw [axisCandidates,mem_filter,ih h,Fin.forall_fin_succ']
    simp only [axisTupleEquiv_apply_succ,axisTupleEquiv_apply_last,Fin.coe_castSucc,Fin.val_last]
    tauto

end PSCC
