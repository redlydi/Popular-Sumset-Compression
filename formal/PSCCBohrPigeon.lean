import PSCC
import PSCCBohrPhase
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
namespace PSCC
open Finset
open scoped BigOperators

theorem large_finite_fibre {G C : Type*} [DecidableEq G] [Fintype C]
    [DecidableEq C] (W : Finset G) (code : G → C) (hW : W.Nonempty) :
    ∃ c : C, (W.filter (fun x => code x = c)).Nonempty ∧
      W.card ≤ Fintype.card C * (W.filter (fun x => code x = c)).card := by
  let f := fun c : C => (W.filter (fun x => code x = c)).card
  obtain ⟨x,hx⟩ := hW
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image (univ : Finset C) f
    ⟨code x,mem_univ _⟩
  have hh : W.card ≤ Fintype.card C * f c := by
    calc
      _ = ∑ t : C, f t := card_eq_sum_card_fiberwise (by intro _ _; exact mem_univ _)
      _ ≤ ∑ _t : C, f c := sum_le_sum (fun t ht => hc t ht)
      _ = _ := by simp [nsmul_eq_mul]
  refine ⟨c,card_pos.mp ?_,hh⟩
  change 0 < f c
  apply Nat.pos_of_ne_zero
  intro hz
  rw [hz,mul_zero] at hh
  exact (not_le_of_gt (card_pos.mpr ⟨x,hx⟩)) hh

theorem phase_grid_difference_witnesses {G : Type*} [AddCommGroup G] [DecidableEq G]
    {J : Type*} [Fintype J] (W B : Finset G) (hW : W.Nonempty) (m : ℕ)
    (code : G → J → Fin m)
    (close : ∀ x ∈ W, ∀ y ∈ W, code x = code y → x-y ∈ B) :
    W.card ≤ m ^ Fintype.card J * B.card := by
  classical
  obtain ⟨c,⟨a,ha⟩,hc⟩ := large_finite_fibre W code hW
  let S := W.filter (fun x => code x = c)
  have hS : S.card ≤ B.card := by
    apply card_le_card_of_injOn (fun x : G => x-a)
    · intro x hx
      obtain ⟨hxW,hxc⟩ := mem_filter.mp hx
      obtain ⟨haW,hac⟩ := mem_filter.mp ha
      exact close x hxW a haW (hxc.trans hac.symm)
    · intro x _ y _ h
      have he := congrArg (fun z : G => z+a) h
      simpa only [sub_add_cancel] using he
  rw [Fintype.card_fun, Fintype.card_fin] at hc
  exact hc.trans (Nat.mul_le_mul_left _ hS)

theorem same_floor_phase_close (m : ℕ) (hm : 0 < (m : ℝ)) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (h : ⌊(m : ℝ)*s⌋₊ = ⌊(m : ℝ)*t⌋₊) :
    |s-t| < 1 / (m : ℝ) := by
  apply (lt_div_iff₀ hm).mpr
  rw [← abs_of_pos hm, ← abs_mul, sub_mul]
  apply abs_lt.mpr
  have he : (⌊(m : ℝ)*s⌋₊ : ℝ) = ⌊(m : ℝ)*t⌋₊ := by rw [h]
  constructor <;> linarith only [he,
    Nat.floor_le (mul_nonneg hm.le hs), Nat.floor_le (mul_nonneg hm.le ht),
    Nat.lt_floor_add_one ((m : ℝ)*s), Nat.lt_floor_add_one ((m : ℝ)*t)]

theorem bohr_phase_box_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    {J : Type*} [Fintype J] (W B : Finset G) (hW : W.Nonempty) (q : ℝ)
    (hq : 0 < q) (hq1 : q ≤ 1) (phase : G → J → ℝ)
    (hphase : ∀ x j, 0 ≤ phase x j ∧ phase x j < 1)
    (close : ∀ x ∈ W, ∀ y ∈ W, (∀ j, |phase x j-phase y j| ≤ q) → x-y ∈ B) :
    (W.card : ℝ) * (q/2) ^ Fintype.card J ≤ (B.card : ℝ) := by
  classical
  let m := ⌈1/q⌉₊
  have hl : 1/q ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 0 < (m : ℝ) := (div_pos zero_lt_one hq).trans_le hl
  have hqm : 1 / (m : ℝ) ≤ q := by
    apply (div_le_iff₀ hm).mpr
    rw [mul_comm]
    exact (div_le_iff₀ hq).mp hl
  let code := fun x j => (⟨⌊(m : ℝ) * phase x j⌋₊,
    (Nat.floor_lt (mul_nonneg hm.le (hphase x j).1)).mpr
      (by simpa only [mul_one] using mul_lt_mul_of_pos_left (hphase x j).2 hm)⟩ : Fin m)
  have hc := phase_grid_difference_witnesses W B hW m code (by
    intro x hx y hy he
    apply close x hx y hy
    intro j
    have h := congrArg (fun f : J → Fin m => (f j).val) he
    exact (same_floor_phase_close m hm _ _ (hphase x j).1 (hphase y j).1 h).le.trans hqm)
  have hcast : (W.card : ℝ) ≤ (m : ℝ) ^ Fintype.card J * (B.card : ℝ) := by
    exact_mod_cast hc
  have hu : (m : ℝ) ≤ 2/q := by
    have hh := Nat.ceil_lt_add_one (div_nonneg zero_le_one hq.le)
    have h1 : 1 ≤ 1/q := by apply (le_div_iff₀ hq).mpr; simpa using hq1
    have h2 : (2 : ℝ)/q = 1/q + 1/q := by rw [← add_div]; norm_num
    rw [h2]
    linarith
  have hprod : (m : ℝ) * (q/2) ≤ 1 := by
    have hh := (le_div_iff₀ hq).mp hu
    calc
      _ = ((m : ℝ) * q) / 2 := by ring
      _ ≤ 2 / 2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = 1 := by norm_num
  calc
    _ ≤ ((m : ℝ)^Fintype.card J * (B.card : ℝ)) * (q/2)^Fintype.card J :=
      mul_le_mul_of_nonneg_right hcast (by positivity)
    _ = ((m : ℝ) * (q/2))^Fintype.card J * (B.card : ℝ) := by rw [mul_pow]; ring
    _ ≤ _ := by
      have hh := pow_le_one₀ (mul_nonneg hm.le (by positivity : 0 ≤ q/2)) hprod
        (n := Fintype.card J)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg B.card)

attribute [local instance] Real.fact_zero_lt_one

theorem bohr_torus_box_lower {G : Type*} [AddCommGroup G] [DecidableEq G]
    {J : Type*} [Fintype J] (W U : Finset G) (hW : W.Nonempty)
    (diff_in : ∀ x ∈ W, ∀ y ∈ W, x-y ∈ U) (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1)
    (χ : J → (G →+ UnitAddCircle)) :
    (W.card : ℝ) * (q/2) ^ Fintype.card J ≤
      ((U.filter (fun x => ∀ j, ‖χ j x‖ ≤ q)).card : ℝ) := by
  classical
  let e := AddCircle.equivIco (1 : ℝ) 0
  let phase := fun x j => (e (χ j x) : ℝ)
  have he (z : UnitAddCircle) : ((e z : ℝ) : UnitAddCircle) = z := e.symm_apply_apply z
  apply bohr_phase_box_lower W _ hW q hq hq1 phase
  · intro x j
    have hh := (e (χ j x)).property
    exact ⟨hh.1, by simpa only [zero_add] using hh.2⟩
  · intro x hx y hy hclose
    refine mem_filter.mpr ⟨diff_in x hx y hy, ?_⟩
    intro j
    rw [map_sub, ← he (χ j x), ← he (χ j y), ← AddCircle.coe_sub]
    change ‖((phase x j-phase y j : ℝ) : UnitAddCircle)‖ ≤ q
    rw [AddCircle.norm_eq]
    simp only [inv_one, one_mul, mul_one]
    exact ((round_le (phase x j-phase y j) 0).trans (by simpa only [Int.cast_zero,sub_zero] using hclose j))

end PSCC

namespace PSCC
open Finset

/-- The box bound as an assertion about the actual Bohr sets used by the
    radius-selection and translation lemmas. -/
theorem phaseBohr_card_lower {G I : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (Γ : Finset I) (phase : I → G →+ UnitAddCircle)
    (q : ℝ) (hq : 0 < q) (hq1 : q ≤ 1) :
    (Fintype.card G:ℝ)*(q/2)^Γ.card ≤ ((phaseBohr Γ phase q).card:ℝ) := by
  classical
  have H := bohr_torus_box_lower (univ : Finset G) univ
    ⟨0,mem_univ _⟩ (fun _ _ _ _ => mem_univ _) q hq hq1 (fun i : ↥Γ => phase i.val)
  have he : (univ : Finset G).filter (fun x => ∀ i : ↥Γ, ‖phase i.val x‖ ≤ q) =
      phaseBohr Γ phase q := by
    ext x
    rw [mem_phaseBohr]
    simp
  simpa only [he,card_univ,Fintype.card_coe] using H

end PSCC
namespace PSCC
open Finset

/-- Logarithmic form of the parameter budget for finding a stable Bohr
    radius. This separates the discrete growth step from its asymptotic
    parameter estimates. -/
theorem phaseBohr_find_slow_growth_log {G I : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (Γ : Finset I) (phase : I → G →+ UnitAddCircle) (r h e : ℝ)
    (r0 : 0 < r) (r1 : r ≤ 1) (h0 : 0 ≤ h) (e0 : 0 ≤ e)
    (j : ℕ) (hj : 0 < j)
    (budget : (Γ.card:ℝ)*Real.log (2/r) ≤ (j:ℝ)*Real.log (1+e/2)) :
    ∃ i < j, let B := phaseBohr Γ phase (r+(i:ℝ)*h)
      let Q := phaseBohr Γ phase h
      ∀ y ∈ Q, let C := B.image (fun z => z+y)
        ((((B\C) ∪ (C\B)).card:ℕ):ℝ) ≤ e*B.card := by
  let g := 1+e/2
  have gp : 0 < g := by unfold g; linarith
  have r2 : 0 < r/2 := by positivity
  have l : Real.log (2/r) = -(Real.log (r/2)) := by
    rw [show (2:ℝ)/r = (r/2)⁻¹ by field_simp, Real.log_inv]
  have budget' : -((Γ.card:ℝ)*Real.log (r/2)) ≤ (j:ℝ)*Real.log g := by
    simpa [g,l] using budget
  have ep : (1:ℝ) ≤ (r/2)^Γ.card*g^j := by
    rw [← Real.exp_log r2,← Real.exp_log gp,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith only [budget'])
  apply phaseBohr_find_slow_growth Γ phase r h e h0 e0 j hj
  calc
    (Fintype.card G:ℝ) = (Fintype.card G:ℝ)*1 := by ring
    _ ≤ (Fintype.card G:ℝ)*((r/2)^Γ.card*g^j) :=
      mul_le_mul_of_nonneg_left ep (Nat.cast_nonneg _)
    _ = ((Fintype.card G:ℝ)*(r/2)^Γ.card)*g^j := by ring
    _ ≤ ((phaseBohr Γ phase r).card:ℝ)*g^j :=
      mul_le_mul_of_nonneg_right (phaseBohr_card_lower Γ phase r r0 r1) (pow_nonneg gp.le _)

end PSCC
