import PSCCGrid

namespace PSCC
open Finset MeasureTheory
open scoped BigOperators

/-- Block index type of a d-dimensional grid with a single blocked axis. -/
abbrev TorusBlocks {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (a : ℕ) :=
  ∀ i : Fin d, Fin (if i=i₀ then a else m i)

noncomputable def torusBlockIndex {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (H a : ℕ) (hH : 0 < H) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = H*a)
    (z : Fin d → UnitAddCircle) : TorusBlocks i₀ m a := by
  classical
  intro i
  by_cases h : i=i₀
  · subst i
    refine ⟨torusCell (m i₀) (z i₀) / H, ?_⟩
    rw [if_pos rfl, Nat.div_lt_iff_lt_mul hH, mul_comm a H, ← hfirst]
    exact torusCell_lt (m i₀) (hm i₀) (z i₀)
  · exact ⟨torusCell (m i) (z i), by simpa [h] using torusCell_lt (m i) (hm i) (z i)⟩

theorem torusBlockIndex_measurable {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (H a : ℕ) (hH : 0 < H) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = H*a) :
    letI : ∀ i : Fin d, MeasurableSpace (Fin (if i=i₀ then a else m i)) := fun _ => ⊤
    Measurable (torusBlockIndex i₀ m H a hH hm hfirst) := by
  classical
  letI : ∀ i : Fin d, MeasurableSpace (Fin (if i=i₀ then a else m i)) := fun _ => ⊤
  apply measurable_pi_lambda
  intro i
  apply measurable_to_countable'
  intro b
  have eq : {z | torusBlockIndex i₀ m H a hH hm hfirst z i = b} =
      {z | (if i=i₀ then torusCell (m i) (z i)/H else torusCell (m i) (z i)) = b.val} := by
    ext z
    constructor
    · intro hz
      have hh := congrArg Fin.val hz
      by_cases h : i=i₀
      · subst i; simpa [torusBlockIndex] using hh
      · simpa [torusBlockIndex,h] using hh
    · intro hz
      apply Fin.ext
      by_cases h : i=i₀
      · subst i; simpa [torusBlockIndex] using hz
      · simpa [torusBlockIndex,h] using hz
  change MeasurableSet {z | torusBlockIndex i₀ m H a hH hm hfirst z i = b}
  rw [eq]
  have hcell := (torusCell_measurable (m i)).comp (show Measurable (fun z : Fin d → UnitAddCircle => z i) from measurable_pi_apply i)
  by_cases h : i=i₀
  · subst i
    simp only [if_pos rfl]
    have Hc : Measurable (fun z : Fin d → UnitAddCircle => torusCell (m i₀) (z i₀)) := hcell
    exact (measurableSet_singleton b.val).preimage
      ((measurable_of_countable (fun k : ℕ => k/H)).comp Hc)
  · simp only [h,if_false]
    exact (measurableSet_singleton b.val).preimage hcell

noncomputable def torusBlockOrigin {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (H a : ℕ) (b : TorusBlocks i₀ m a) (i : Fin d) : ℝ :=
  (if i=i₀ then (b i).val*H else (b i).val : ℕ)/(m i:ℝ)

/-- The target cell is in its block after subtracting the low-bit
    displacement on the first coordinate, with width 1/m_i error. -/
theorem torusBlock_position {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ)
    (D a : ℕ) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = 2^D*a)
    (z : Fin d → UnitAddCircle) :
    let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst z
    ∃ bits : ℕ → Bool, ∀ i,
      ∃ x : ℝ, 0 ≤ x ∧ x < 1/(m i:ℝ) ∧
        z i = ((torusBlockOrigin i₀ m (2^D) a b i +
          (if i=i₀ then ∑ j ∈ range D, if bits j then (2:ℝ)^j/m i else 0 else 0) +x : ℝ) :
          UnitAddCircle) := by
  classical
  intro b
  obtain ⟨B,bits,x,x0,x1,bEq,pos⟩ :=
    torusCell_block_remainder (m i₀) D (hm i₀) (z i₀)
  refine ⟨bits,?_⟩
  intro i
  by_cases h : i=i₀
  · subst i
    refine ⟨x,x0,x1,?_⟩
    have ee : torusBlockOrigin i₀ m (2^D) a b i₀ = ((B*2^D:ℕ):ℝ)/m i₀ := by
      simp [torusBlockOrigin,b,torusBlockIndex,bEq]
    simpa only [ee,if_pos rfl] using pos
  · let x := torusRep (z i) - ((torusCell (m i) (z i):ℝ)/m i)
    obtain ⟨x0,x1⟩ := torusCell_interval (m i) (hm i) (z i)
    refine ⟨x,x0,x1,?_⟩
    have e : torusBlockOrigin i₀ m (2^D) a b i = (torusCell (m i) (z i):ℝ)/m i := by
      unfold torusBlockOrigin
      simp [h,b,torusBlockIndex]
    rw [e,if_neg h,add_zero]
    have h' : (torusCell (m i) (z i):ℝ)/(m i:ℝ)+x = torusRep (z i) := by unfold x; ring
    rw [h',torusRep_cast]

end PSCC
