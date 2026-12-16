import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PSCC
open Filter Asymptotics
open scoped Topology

theorem tree_offset_count_eventually :
    ∀ᶠ L : ℝ in atTop, ∀ (D j : ℕ), j < D → (2:ℝ)^D ≤ L →
      (2*(⌈Real.exp (L^(3/4:ℝ))⌉₊ : ℝ)+1)^(j+1) ≤ Real.exp (L/10) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlittle := (isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4))) (show 0 < Real.log 2/20 by positivity)
  filter_upwards [eventually_ge_atTop (16 : ℝ), hlittle] with L hL he D j hj hD
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have h₀ : Real.log L ≤ (Real.log 2/20)*L^(1/4:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
      abs_of_nonneg (Real.rpow_nonneg hL0.le _)] using he
  let u := L^(3/4:ℝ)
  let a := Real.exp u
  let R := ⌈a⌉₊
  let b : ℝ := 2*(R : ℝ)+1
  have hu : 0 ≤ u := Real.rpow_nonneg hL0.le _
  have hu4 : 4 ≤ u := by
    calc
      _ = Real.sqrt 16 := ((Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt hL
      _ = L ^ (1/2:ℝ) := Real.sqrt_eq_rpow _
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have ha1 : 1 ≤ a := by
    dsimp [a]
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr hu
  have hb : b ≤ 5*a := by
    have hr := Nat.ceil_lt_add_one (zero_le_one.trans ha1)
    dsimp [b,R]
    linarith
  have hb0 : 0 < b := by dsimp [b]; positivity
  have hlb : Real.log b ≤ 2*u := by
    have hl := Real.log_le_log hb0 hb
    change Real.log b ≤ Real.log (5*Real.exp u) at hl
    rw [Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at hl
    have h5 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)
    linarith
  have hDlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) D) hD
  rw [Real.log_pow] at hDlog
  have hjD : ((j+1 : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.succ_le_of_lt hj
  have hjlog : ((j+1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log L :=
    (mul_le_mul_of_nonneg_right hjD hlog2.le).trans hDlog
  have hmain : ((j+1 : ℕ) : ℝ)*Real.log b ≤ L/10 := by
    apply le_of_mul_le_mul_right _ hlog2
    calc
      _ ≤ ((j+1 : ℕ) : ℝ)*(2*u)*Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)) hlog2.le
      _ = (((j+1 : ℕ) : ℝ)*Real.log 2)*(2*u) := by ring
      _ ≤ Real.log L*(2*u) := mul_le_mul_of_nonneg_right hjlog (by positivity)
      _ ≤ ((Real.log 2/20)*L^(1/4:ℝ))*(2*u) := mul_le_mul_of_nonneg_right h₀ (by positivity)
      _ = _ := by
        dsimp [u]
        calc
          _ = (L^(1/4:ℝ) * L^(3/4:ℝ)) / 10 * Real.log 2 := by ring
          _ = _ := by rw [← Real.rpow_add hL0, show (1/4:ℝ)+(3/4:ℝ)=1 by norm_num,Real.rpow_one]
  change b^(j+1) ≤ Real.exp (L/10)
  apply (Real.log_le_log_iff (pow_pos hb0 _) (Real.exp_pos _)).mp
  rwa [Real.log_pow,Real.log_exp]

theorem tree_forbidden_product_numeric (L K F Q U W : ℝ)
    (hL : 0 ≤ L) (_hK : 0 ≤ K) (_hF : 0 ≤ F) (hQ : 0 ≤ Q)
    (smallK : 4*K ≤ Real.exp (L/2))
    (forbid : F ≤ Real.exp (L/10)) (hQmax : Q ≤ K*Real.exp L)
    (hU : Real.exp ((9/10)*L) ≤ U) (hW : Real.exp ((99/100)*L) ≤ W) :
    F*4*Q ≤ U*W := by
  calc
    _ ≤ Real.exp (L/10)*4*(K*Real.exp L) := by gcongr
    _ = (4*K)*(Real.exp (L/10)*Real.exp L) := by ring
    _ ≤ Real.exp (L/2)*(Real.exp (L/10)*Real.exp L) :=
      mul_le_mul_of_nonneg_right smallK (by positivity)
    _ = Real.exp (L/2+(L/10+L)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp ((9/10)*L+(99/100)*L) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp ((9/10)*L)*Real.exp ((99/100)*L) := Real.exp_add _ _
    _ ≤ _ := mul_le_mul hU hW (Real.exp_pos _).le ((Real.exp_pos _).le.trans hU)

theorem tree_forbidden_budget_eventually (K : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ (D j : ℕ) (Q U W : ℝ),
      j < D → (2:ℝ)^D ≤ L → 0 ≤ Q → Q ≤ K*Real.exp L →
      Real.exp ((9/10)*L) ≤ U → Real.exp ((99/100)*L) ≤ W →
      (2*(⌈Real.exp (L^(3/4:ℝ))⌉₊ : ℝ)+1)^(j+1) * 4*Q ≤ U*W := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), tree_offset_count_eventually,
    eventually_ge_atTop (2*Real.log (4*K))] with L hL hcount hKlog D j Q U W hD hDL hQ hQmax hU hW
  have hk : 4*K ≤ Real.exp (L/2) := by
    rcases eq_or_lt_of_le hK with rfl | hk
    · simpa only [mul_zero] using (Real.exp_pos (L/2)).le
    · apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
      rw [Real.log_exp]
      linarith
  apply tree_forbidden_product_numeric L K _ Q U W hL hK (by positivity) hQ hk
    (hcount D j hD hDL) hQmax hU hW

theorem tree_forbidden_budget_eventually_n (K c : ℝ) (hK : 0 ≤ K) (hc : c ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∀ (D j : ℕ) (Q U W : ℝ),
      j < D → (2:ℝ)^D ≤ c*Real.log n → 0 ≤ Q → Q ≤ K*n →
      n^(9/10:ℝ) ≤ U → n^(99/100:ℝ) ≤ W →
      (2*(⌈Real.exp ((Real.log n)^(3/4:ℝ))⌉₊ : ℝ)+1)^(j+1) * 4*Q ≤ U*W := by
  have hh := Real.tendsto_log_atTop.eventually (tree_forbidden_budget_eventually K hK)
  filter_upwards [eventually_ge_atTop (1:ℝ), hh] with n hn h D j Q U W hj hDL hQ hQmax hU hW
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hL : 0 ≤ Real.log n := Real.log_nonneg hn
  have hD : (2:ℝ)^D ≤ Real.log n := hDL.trans
    ((mul_le_mul_of_nonneg_right hc hL).trans_eq (one_mul _))
  apply h D j Q U W hj hD hQ
  · rwa [Real.exp_log hn0]
  · rw [mul_comm, ← Real.rpow_def_of_pos hn0]
    exact hU
  · rw [mul_comm, ← Real.rpow_def_of_pos hn0]
    exact hW

end PSCC

