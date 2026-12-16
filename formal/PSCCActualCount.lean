import PSCCActualPlacement
import PSCCAxesLaw
import PSCCAxesFactor
import PSCCRootCount
import PSCCRootSeed

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

noncomputable def torusCandidateFamily {d : ℕ} (X : Family) (v r : Fin d → ℝ)
    (α β : Fin d → UnitAddCircle) : Family := by
  classical
  exact X.filter fun x => torusFreqHom α x+β ∈ torusCandidateBox v r

theorem torusFreqHom_continuous {d : ℕ} (x : ℤ) :
    Continuous (fun α : Fin d → UnitAddCircle => torusFreqHom α x) := by
  exact continuous_pi fun i => (continuous_apply i).zsmul x

/-- Count error for one specific grid block in the product law of
    conditioned frequency vector and independent first bias. -/
theorem torus_candidate_vector_count_failure (X : Family) (hX : X.Nonempty)
    (v r p : ℕ → ℝ) (d : ℕ) (d0 : 0 < d)
    (A : ℕ → Set UnitAddCircle)
    (r0 : ∀ i, 0 < r i) (r1 : ∀ i, r i ≤ 1) (p0 : ∀ i, 0 < p i)
    (hl : ∀ i, ENNReal.ofReal (p i) ≤ (volume : Measure UnitAddCircle) (A i)) :
    let q := (X.card:ℝ)*(∏ j ∈ range d, r j)/2
    let μ := Measure.pi (fun i : Fin d => alignedFrequency (A i.val))
    (μ.prod (volume : Measure (Fin d → UnitAddCircle)))
        {z : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle) |
          ((torusCandidateFamily X (fun i => v i.val) (fun i => r i.val) z.1 z.2).card:ℝ) < q} ≤
      ∑ i ∈ range d, ENNReal.ofReal (9*(d:ℝ)^2/q/p i) := by
  classical
  intro q μ
  let ν (i : ℕ) := conditionedAxis ((A i) ×ˢ Set.univ)
  have hmass (i : ℕ) : ENNReal.ofReal (p i) ≤ unitTorusPairVolume ((A i) ×ˢ Set.univ) := by
    unfold unitTorusPairVolume
    rw [Measure.prod_prod]
    simpa [AddCircle.measure_univ] using hl i
  haveI : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    conditionedAxis_probability _ _ (p0 i) (hmass i)
  have hAN (i : Fin d) : (volume : Measure UnitAddCircle) (A i.val) ≠ 0 :=
    (ne_of_gt ((ENNReal.ofReal_pos.mpr (p0 _)).trans_le (hl _)))
  let e := (axisTupleEquiv (Γ:=UnitAddCircle × UnitAddCircle) d).trans
    (MeasurableEquiv.arrowProdEquivProdArrow UnitAddCircle UnitAddCircle (Fin d))
  have eqμ : MeasurePreserving e (axisLaw ν d) (μ.prod volume) :=
    (aligned_vectors_independent (fun i : Fin d => A i.val) hAN).comp (axisTupleEquiv_preserving ν d)
  let Y := Fin d → UnitAddCircle
  let F (z : Y × Y) := torusCandidateFamily X (fun i => v i.val) (fun i => r i.val) z.1 z.2
  let B : Set (Y × Y) := {z | (F z).card < (q:ℝ)}
  have meas (x : ℤ) (_ : x ∈ X) :
      MeasurableSet {z : Y × Y | torusFreqHom z.1 x+z.2 ∈
        torusCandidateBox (fun i => v i.val) (fun i => r i.val)} :=
    (torusCandidateBox_measurable _ _).preimage
      (((torusFreqHom_continuous x).measurable.comp measurable_fst).add measurable_snd)
  letI : MeasurableSpace ↥X.powerset := ⊤
  letI : MeasurableSingletonClass ↥X.powerset := ⟨fun _ => trivial⟩
  have me := rootCandidates_measurable X _ meas
  have mB : MeasurableSet B := by
    have H := (measurable_of_countable (fun z : ↥X.powerset => (z.val.card:ℝ))).comp me
    exact measurableSet_lt H measurable_const
  have pre : e ⁻¹' B = {h | ((axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) d h).card:ℝ) < q} := by
    ext h
    change (F (e h)).card < (q:ℝ) ↔ _
    have eq : F (e h) = axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) d h := by
      ext x
      rw [axisCandidates_tuple]
      dsimp only [F,torusCandidateFamily]
      rw [mem_filter]
      refine and_congr_right (fun _ => ?_)
      change (torusFreqHom (e h).1 x + (e h).2 ∈
        torusCandidateBox (fun i => v i.val) (fun i => r i.val)) ↔ _
      unfold torusCandidateBox
      simp only [Set.mem_pi,Set.mem_univ,true_implies]
      rfl
    simp [eq]
  rw [← eqμ.measure_preimage mB.nullMeasurableSet,pre]
  exact torus_candidate_count_failure X hX v r p d d0 (fun i => A i ×ˢ Set.univ) r0 r1 p0 hmass

end PSCC
