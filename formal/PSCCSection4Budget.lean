import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace PSCC

/-- Write b=L^a and t=L^12. This is the finite algebraic ledger for
the two Ruzsa transfers, pivot translate pool, and fourfold model size. -/
theorem section4_group_model_budget (n b t C h m z q K : ℝ)
    (hn : 0 < n) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hC0 : 0 ≤ C) (hq0 : 0 ≤ q) (hK0 : 0 ≤ K)
    (hC : C ≤ n*b^9) (hh : n/(b^4*t) ≤ h) (hm : n/b ≤ m)
    (hz : n/b ≤ z) (hzUpper : z ≤ n) (hq : q ≤ b) (hK : K ≤ b) :
    (q*(((C^2/h)^2/m)/z))^4*(K^8*z) ≤ n*b^196*t^8 := by
  have hb0 : 0 < b := zero_lt_one.trans_le hb
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have hh0 : 0 < h := (div_pos hn (mul_pos (pow_pos hb0 _) ht0)).trans_le hh
  have hm0 : 0 < m := (div_pos hn hb0).trans_le hm
  have hz0 : 0 < z := (div_pos hn hb0).trans_le hz
  have h₁ : C^2/h ≤ n*b^22*t := by
    calc
      _ ≤ (n*b^9)^2/(n/(b^4*t)) := by gcongr
      _ = _ := by field_simp [hn.ne',hb0.ne',ht0.ne']; ring
  have h₁0 : 0 ≤ C^2/h := div_nonneg (sq_nonneg _) hh0.le
  have h₂ : (C^2/h)^2/m ≤ n*b^45*t^2 := by
    calc
      _ ≤ (n*b^22*t)^2/(n/b) := by gcongr
      _ = _ := by field_simp [hn.ne',hb0.ne']; ring
  have h₂0 : 0 ≤ (C^2/h)^2/m := div_nonneg (sq_nonneg _) hm0.le
  have h₃ : ((C^2/h)^2/m)/z ≤ b^46*t^2 := by
    calc
      _ ≤ (n*b^45*t^2)/(n/b) := by gcongr
      _ = _ := by field_simp [hn.ne',hb0.ne']; ring
  have h₃0 : 0 ≤ ((C^2/h)^2/m)/z := div_nonneg h₂0 hz0.le
  have h₄ : q*(((C^2/h)^2/m)/z) ≤ b^47*t^2 := by
    calc
      _ ≤ b*(b^46*t^2) := mul_le_mul hq h₃ h₃0 hb0.le
      _ = _ := by ring
  have h₅ : K^8*z ≤ b^8*n :=
    mul_le_mul (pow_le_pow_left₀ hK0 hK _) hzUpper hz0.le (pow_nonneg hb0.le _)
  have h₄0 : 0 ≤ q*(((C^2/h)^2/m)/z) := mul_nonneg hq0 h₃0
  calc
    _ ≤ (b^47*t^2)^4*(b^8*n) := by
      exact mul_le_mul (pow_le_pow_left₀ h₄0 h₄ _) h₅
        (mul_nonneg (pow_nonneg hK0 _) hz0.le) (by positivity)
    _ = _ := by ring

theorem section4_group_model_log_power (n L C h m z q K : ℝ) (a : ℕ)
    (hn : 0 < n) (hL : 1 ≤ L)
    (hC0 : 0 ≤ C) (hq0 : 0 ≤ q) (hK0 : 0 ≤ K)
    (hC : C ≤ n*L^(9*a)) (hh : n/L^(4*a+12) ≤ h) (hm : n/L^a ≤ m)
    (hz : n/L^a ≤ z) (hzUpper : z ≤ n) (hq : q ≤ L^a) (hK : K ≤ L^a) :
    (q*(((C^2/h)^2/m)/z))^4*(K^8*z) ≤ n*L^(196*a+96) := by
  have H := section4_group_model_budget n (L^a) (L^12) C h m z q K hn
    (one_le_pow₀ hL) (one_le_pow₀ hL) hC0 hq0 hK0
  have hC' : C ≤ n*(L^a)^9 := by simpa only [← pow_mul, Nat.mul_comm a 9] using hC
  have hh' : n/((L^a)^4 * L^12) ≤ h := by
    simpa only [← pow_mul, Nat.mul_comm a 4, ← pow_add] using hh
  have h := H hC' hh' hm hz hzUpper hq hK
  rw [← pow_mul, ← pow_mul, mul_assoc n, ← pow_add, Nat.mul_comm a 196] at h
  exact h

theorem section4_log_size_comparison (n u δ : ℝ) (hn : 0 < n) (hδ : 0 < δ)
    (low : (δ/2)*n ≤ u) (large : -2*Real.log (δ/2) ≤ Real.log n) :
    Real.log n/2 ≤ Real.log u := by
  have hp : 0 < δ/2 := by positivity
  have hm := Real.log_le_log (mul_pos hp hn) low
  rw [Real.log_mul hp.ne' hn.ne'] at hm
  linarith

theorem section4_absorb_model_constant (n u δ d : ℝ) (B : ℕ)
    (hn : 0 < n) (hδ : 0 < δ) (Lpos : 0 ≤ Real.log n)
    (size : (δ/2)*n ≤ u) (half : Real.log n/2 ≤ Real.log u)
    (bound : d ≤ n*(Real.log n)^B)
    (large : (20/δ)*(2:ℝ)^B ≤ Real.log u) :
    10*d ≤ u*(Real.log u)^(B+1) := by
  let L := Real.log n
  let M := Real.log u
  have hu : 0 < u := (mul_pos (by positivity : 0 < δ/2) hn).trans_le size
  have hM : 0 ≤ M := (by positivity : 0 ≤ L/2).trans half
  have hsize : n ≤ u*(2/δ) := by
    calc
      n ≤ u*2/δ := (le_div_iff₀ hδ).mpr (by nlinarith)
      _ = _ := by ring
  have hpow : L^B ≤ (2*M)^B :=
    pow_le_pow_left₀ Lpos (by change L/2 ≤ M at half; linarith) _
  calc
    _ ≤ 10*(n*L^B) := mul_le_mul_of_nonneg_left bound (by norm_num)
    _ ≤ 10*((u*(2/δ))*(2*M)^B) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hsize hpow (pow_nonneg Lpos _) (by positivity))
        (by norm_num)
    _ = u*(M^B*((20/δ)*(2:ℝ)^B)) := by rw [mul_pow]; ring
    _ ≤ u*(M^B*M) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left large (pow_nonneg hM _)) hu.le
    _ = u*M^(B+1) := by rw [pow_succ]

theorem section4_uniform_log_threshold (L δ : ℝ) (hL : 4 ≤ L)
    (hδ : 0 < δ) (density : 1 ≤ δ^9 * L) :
    -2*Real.log (δ/2) ≤ L := by
  have hL0 : 0 < L := by linarith
  have h := Real.log_le_log zero_lt_one density
  rw [Real.log_one, Real.log_mul (pow_pos hδ _).ne' hL0.ne', Real.log_pow] at h
  have hl := Real.log_le_sub_one_of_pos hL0
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.log_div hδ.ne' (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num at h h₂
  linarith

theorem section4_uniform_absorption_threshold (L δ : ℝ) (B : ℕ)
    (hL : 1 ≤ L) (hδ : 0 < δ) (density : 1 ≤ δ^9 * L)
    (huge : (40*(2:ℝ)^B)^9 ≤ L) :
    (20/δ)*(2:ℝ)^B ≤ L/2 := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hL8 : L ≤ L^8 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1 ≤ (8:ℕ)))
  have hp : (40*(2:ℝ)^B)^9 ≤ (L*δ)^9 := by
    calc
      _ ≤ L := huge
      _ ≤ L^8 := hL8
      _ ≤ L^8*(δ^9*L) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left density (pow_nonneg hL0.le _)
      _ = _ := by ring
  have hh : 40*(2:ℝ)^B ≤ L*δ :=
    le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (mul_nonneg hL0.le hδ.le) hp
  have he : (20/δ)*(2:ℝ)^B = (20*(2:ℝ)^B)/δ := by ring
  rw [he]
  apply (div_le_iff₀ hδ).mpr
  linarith

end PSCC

