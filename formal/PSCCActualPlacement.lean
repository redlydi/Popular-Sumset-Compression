import PSCCGridBlocks
import PSCCFirstList

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

attribute [local instance] Real.fact_zero_lt_one

noncomputable def torusCandidateBox {d : ℕ} (v r : Fin d → ℝ) :
    Set (Fin d → UnitAddCircle) :=
  Set.pi Set.univ (fun i => unitTorusArc (v i) (r i))

theorem torusCandidateBox_measurable {d : ℕ} (v r : Fin d → ℝ) :
    MeasurableSet (torusCandidateBox v r) :=
  MeasurableSet.pi (Set.to_countable _) (fun i _ => unitTorusArc_measurable (v i) (r i))

theorem torusCandidateBox_volume {d : ℕ} (v r : Fin d → ℝ)
    (rr : ∀ i, r i ≤ 1) :
    volume (torusCandidateBox v r) = ∏ i, ENNReal.ofReal (r i) := by
  unfold torusCandidateBox
  rw [volume_pi_pi]
  exact prod_congr rfl fun i _ => unitTorusArc_volume _ _ (rr i)

theorem unitTorusArc_based {z : UnitAddCircle} {v r : ℝ} (hz : z ∈ unitTorusArc v r) :
    ∃ a : ℝ, a ∈ Set.Icc 0 r ∧ z = ((v+a:ℝ):UnitAddCircle) := by
  let e := AddCircle.measurableEquivIoc (1:ℝ) v
  have H : ((e z):ℝ) ∈ Set.Ioc v (v+r) := hz
  refine ⟨(e z:ℝ)-v,⟨by linarith [H.1],by linarith [H.2]⟩,?_⟩
  rw [show v+((e z:ℝ)-v)=(e z:ℝ) by ring]
  exact (e.symm_apply_apply z).symm

/-- The frequency vector induces the same homomorphism in all three
    biased maps F, G, and J. -/
def torusFreqHom {d : ℕ} (α : Fin d → UnitAddCircle) : ℤ →+ (Fin d → UnitAddCircle) where
  toFun x := fun i => x • α i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp [add_zsmul]

noncomputable def firstPhase {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (i : Fin d) (j : ℕ) : ℝ :=
  if i=i₀ then (2:ℝ)^j/m i else 0

/-- A root in the selected block's small box supplies exactly the ideal
    low-bit path for J(s), up to the allowed total phase error. -/
theorem actual_leaf_in_partner_window {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (D a : ℕ) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = 2^D*a)
    (u : ℕ → ℤ) (α β ζ : Fin d → UnitAddCircle)
    (r q : Fin d → ℝ) (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, (D:ℝ)*q i ≤ r i)
    (align : ∀ i, ∀ j < D, ‖(u j) • α i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i)
    (x s : ℤ)
    (rootBox :
      let z := torusFreqHom α s+β+ζ
      let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst z
      torusFreqHom α x+β ∈ torusCandidateBox (torusBlockOrigin i₀ m (2^D) a b) r) :
    ∃ bits : ℕ → Bool,
      torusFreqHom α (s-treeCentre u bits x D 0)+ζ ∈
        torusBaseBox d (fun i => 1/(m i:ℝ)) r := by
  classical
  let z := torusFreqHom α s+β+ζ
  let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst z
  obtain ⟨bits,steps⟩ := torusBlock_position i₀ m D a hm hfirst z
  refine ⟨bits,?_⟩
  intro i _
  obtain ⟨v,hv0,hv1,place⟩ := steps i
  have rootmem : (torusFreqHom α x+β) i ∈ unitTorusArc (torusBlockOrigin i₀ m (2^D) a b i) (r i) :=
    rootBox i (Set.mem_univ _)
  obtain ⟨w,hw,root⟩ := unitTorusArc_based rootmem
  let ideal (j : ℕ) := if bits j then firstPhase i₀ m i j else 0
  let actual (j : ℕ) : UnitAddCircle := if bits j then u j • α i else 0
  have ha (j : ℕ) (hj : j < D) : ‖actual j-(ideal j:UnitAddCircle)‖ ≤ q i := by
    by_cases h : bits j = true
    · simpa [ideal,actual,h] using align i j hj
    · simpa [ideal,actual,h] using q0 i
  have hplace : z i =
      ((torusBlockOrigin i₀ m (2^D) a b i:ℝ):UnitAddCircle) +
      ((∑ j ∈ range D, ideal j:ℝ):UnitAddCircle) +(v:UnitAddCircle) := by
    rw [← AddCircle.coe_add,← AddCircle.coe_add]
    by_cases h : i=i₀
    · simpa [ideal,firstPhase,h] using place
    · simpa [ideal,firstPhase,h] using place
  let leaf := (torusFreqHom α (treeCentre u bits x D 0)+β) i
  have hl : leaf = (torusFreqHom α x+β) i+∑ j ∈ range D, actual j := by
    unfold leaf treeCentre
    rw [Nat.Ico_zero_eq_range]
    change (x+∑ h ∈ range D, (if bits h then u h else 0)) • α i + β i =
      x • α i + β i + ∑ j ∈ range D, actual j
    let f : ℤ →+ UnitAddCircle :=
      { toFun := fun z => z • α i
        map_zero' := by simp
        map_add' := fun a b => add_zsmul _ _ _ }
    have hh := map_sum f (fun h => if bits h then u h else 0) (range D)
    change (∑ h ∈ range D, (if bits h then u h else 0)) • α i =
      ∑ h ∈ range D, (if bits h then u h else 0) • α i at hh
    rw [add_zsmul,hh]
    have he (j : ℕ) : (if bits j then u j else 0) • α i = actual j := by
      by_cases hh : bits j = true <;> simp [actual,hh]
    simp_rw [he]
    abel
  have re : (torusFreqHom α x+β) i =
      ((torusBlockOrigin i₀ m (2^D) a b i:ℝ):UnitAddCircle)+(w:UnitAddCircle) :=
    root.trans (AddCircle.coe_add 1 _ _)
  have H := torus_placement_base_window _ _ _ _ (1/(m i:ℝ)) (r i) (q i) w v
    D ideal actual hw ⟨hv0,hv1.le⟩ ha (hq i) re hplace hl
  have he : z i-leaf = (torusFreqHom α (s-treeCentre u bits x D 0)+ζ) i := by
    change (s • α i + β i + ζ i) - ((treeCentre u bits x D 0) • α i + β i) = _
    change (s • α i + β i + ζ i) - ((treeCentre u bits x D 0) • α i + β i) =
      (s-treeCentre u bits x D 0) • α i + ζ i
    rw [sub_zsmul]
    abel
  rw [he] at H
  exact H

end PSCC
