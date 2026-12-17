import PSCCBohrPigeon


namespace PSCC
open Finset
open scoped Pointwise

/-- Turn the phase-box entropy budget into an actual slow cardinality step. -/
theorem phaseBohr_ratio_log {G I : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (Γ : Finset I) (phase : I → G →+ UnitAddCircle) (r h g : ℝ)
    (r0 : 0 < r) (r1 : r ≤ 1) (g0 : 0 < g) (j : ℕ) (hj : 0 < j)
    (budget : (Γ.card:ℝ)*Real.log (2/r) ≤ (j:ℝ)*Real.log g) :
    ∃ i < j, ((phaseBohr Γ phase (r+((i+1:ℕ):ℝ)*h)).card:ℝ) ≤
      g*((phaseBohr Γ phase (r+(i:ℝ)*h)).card:ℝ) := by
  let seq := fun i : ℕ => phaseBohr Γ phase (r+(i:ℝ)*h)
  have l : Real.log (2/r) = -(Real.log (r/2)) := by
    rw [show (2:ℝ)/r = (r/2)⁻¹ by field_simp, Real.log_inv]
  rw [l] at budget
  have ep : (1:ℝ) ≤ (r/2)^Γ.card*g^j := by
    rw [← Real.exp_log (by positivity : 0 < r/2),← Real.exp_log g0,
      ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [budget])
  apply nested_card_ratio seq j g hj g0.le
  calc
    _ ≤ (Fintype.card G:ℝ) := Nat.cast_le.mpr (card_le_univ (seq j))
    _ = (Fintype.card G:ℝ)*1 := by ring
    _ ≤ (Fintype.card G:ℝ)*((r/2)^Γ.card*g^j) :=
      mul_le_mul_of_nonneg_left ep (Nat.cast_nonneg _)
    _ = ((Fintype.card G:ℝ)*(r/2)^Γ.card)*g^j := by ring
    _ ≤ ((seq 0).card:ℝ)*g^j := by
      simpa [seq] using mul_le_mul_of_nonneg_right
        (phaseBohr_card_lower Γ phase r r0 r1) (pow_nonneg g0.le j)

/-- The three radii in §5, including the doubling bound on the smaller
    periods and the simultaneous translation stability of the larger one. -/
theorem phaseBohr_three_radii {G I : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (Γ : Finset I) (phase : I → G →+ UnitAddCircle)
    (t e : ℝ) (j : ℕ) (t0 : 0 < t) (t1 : t ≤ 1) (hj : 0 < j)
    (budgetP : (Γ.card:ℝ)*Real.log (2/t) ≤ (j:ℝ)*Real.log (1+e^2/2))
    (budgetQ : (Γ.card:ℝ)*Real.log (4/(t/j)) ≤ (j:ℝ)*Real.log 2) :
    let h := t/j
    let h' := h/(2*j)
    ∃ s ∈ Set.Ico t (2*t), ∃ q ∈ Set.Ico (h/2) h,
      let P := phaseBohr Γ phase s
      let Q := phaseBohr Γ phase q
      let W := phaseBohr Γ phase h'
      (∀ y ∈ Q, let C := P.image (fun z => z+y)
        (((P\C) ∪ (C\P)).card:ℝ) ≤ e^2*P.card) ∧
      ((Q+W).card:ℝ) ≤ 2*Q.card ∧
      (Fintype.card G:ℝ)*(h'/2)^Γ.card ≤ W.card ∧
      (Fintype.card G:ℝ)*(h'/2)^Γ.card ≤ Q.card := by
  intro h h'
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hp : 0 < h := by dsimp [h]; positivity
  have hle : h ≤ t := div_le_self t0.le j1
  have hh : h*j=t := by dsimp [h]; field_simp
  have hp' : 0 < h' := by dsimp [h']; positivity
  have hle' : h' ≤ h/2 := by
    change h/(2*j) ≤ h/2
    exact div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith)
  have hh' : h' * j = h/2 := by dsimp only [h']; field_simp; ring
  have bq : (Γ.card:ℝ)*Real.log (2/(h/2)) ≤ (j:ℝ)*Real.log 2 := by
    convert budgetQ using 3; dsimp only [h]; ring
  obtain ⟨i,hi,stable⟩ := phaseBohr_find_slow_growth_log Γ phase t h (e^2) t0 t1
    hp.le (sq_nonneg e) j hj budgetP
  obtain ⟨l,hl,slow⟩ := phaseBohr_ratio_log Γ phase (h/2) h' 2
    (by positivity) (by linarith) (by norm_num) j hj bq
  let s := t+(i:ℝ)*h
  let q := h/2+(l:ℝ)*h'
  have ismall : (i:ℝ)*h < t := by
    rw [← hh,mul_comm h]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hi) hp
  have lsmall : (l:ℝ)*h' < h/2 := by
    rw [← hh',mul_comm h']
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hl) hp'
  have qmin : h/2 ≤ q := le_add_of_nonneg_right (by positivity)
  have qmax : q < h := by dsimp only [q]; linarith only [lsmall]
  refine ⟨s,⟨le_add_of_nonneg_right (by positivity),by dsimp only [s]; linarith only [ismall]⟩,
    q,⟨qmin,qmax⟩, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact stable y (phaseBohr_mono Γ phase qmax.le hy)
  · have sub : phaseBohr Γ phase q + phaseBohr Γ phase h' ⊆
        phaseBohr Γ phase (h/2+((l+1:ℕ):ℝ)*h') := by
      intro z hz
      obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_add.mp hz
      have := phaseBohr_add Γ phase hx hy
      convert this using 1
      simp only [q,Nat.cast_succ]
      ring
    exact (Nat.cast_le.mpr (card_le_card sub)).trans slow
  · exact phaseBohr_card_lower Γ phase h' hp' (by linarith)
  · exact (phaseBohr_card_lower Γ phase h' hp' (by linarith)).trans
      (Nat.cast_le.mpr (card_le_card (phaseBohr_mono Γ phase (hle'.trans qmin))))

end PSCC
