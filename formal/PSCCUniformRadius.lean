import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PSCC
open Filter Asymptotics
open scoped Topology

theorem uniform_radius_entropy_eventually (C A eps : ℝ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (he : 0 < eps) :
    ∀ᶠ L : ℝ in atTop, ∀ k r : ℝ, 0 ≤ k →
      k ≤ C*L^(12/17:ℝ)*Real.log L → 0 < r →
      Real.log (2/r) ≤ A*Real.log L →
      k*Real.log (2/r) ≤ eps*L^(13/17:ℝ) := by
  let b := min 1 (eps/(1+C*A))
  have b0 : 0 < b := lt_min (by norm_num) (by positivity)
  have b1 : b ≤ 1 := min_le_left _ _
  have hb : b*(1+C*A) ≤ eps := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h := (isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/34))) b0
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with L hL he' k r hk0 hk _ hr
  have L0 : 0 < L := by linarith
  have l0 := Real.log_nonneg hL
  have hlog : Real.log L ≤ b*L^(1/34:ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg l0,
      abs_of_nonneg (Real.rpow_nonneg L0.le _)] using he'
  have hlog2 := pow_le_pow_left₀ l0 hlog 2
  have hp : (L^(1/34:ℝ))^2 = L^(1/17:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul L0.le]; norm_num
  have hcoeff : C*A*b^2 ≤ eps := by
    calc
      _ ≤ C*A*b := mul_le_mul_of_nonneg_left (by nlinarith only [b0,b1]) (mul_nonneg hC hA)
      _ ≤ b*(1+C*A) := by nlinarith only [b0]
      _ ≤ eps := hb
  calc
    _ ≤ k*(A*Real.log L) := mul_le_mul_of_nonneg_left hr hk0
    _ ≤ (C*L^(12/17:ℝ)*Real.log L)*(A*Real.log L) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = (C*A*L^(12/17:ℝ))*(Real.log L)^2 := by ring
    _ ≤ (C*A*L^(12/17:ℝ))*(b*L^(1/34:ℝ))^2 :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = (C*A*b^2)*(L^(12/17:ℝ)*L^(1/17:ℝ)) := by
      rw [mul_pow,hp]; ring
    _ ≤ eps*(L^(12/17:ℝ)*L^(1/17:ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by rw [← Real.rpow_add L0,show (12/17:ℝ)+1/17=13/17 by norm_num]

theorem uniform_radius_size_eventually (C A : ℝ) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∀ᶠ n : ℝ in atTop, ∀ (k : ℕ) (r N : ℝ), n ≤ N → 0 < r →
      (k:ℝ) ≤ C*(Real.log n)^(12/17:ℝ)*Real.log (Real.log n) →
      Real.log (2/r) ≤ A*Real.log (Real.log n) →
      n^(99/100:ℝ) ≤ N*(r/2)^k := by
  have hh := Real.tendsto_log_atTop.eventually
    (uniform_radius_entropy_eventually C A (1/100) hC hA (by norm_num))
  have hh' := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,hh'] with n hn h hL k r N hN hr hk hrl
  let L := Real.log n
  have L0 : 0 < L := by linarith
  have hn0 : 0 < n := by linarith
  have hbudget := h k r (Nat.cast_nonneg _) hk hr hrl
  have hp : L^(13/17:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (13/17:ℝ)≤1))
  have hE : (k:ℝ)*Real.log (2/r) ≤ L/100 := hbudget.trans (by linarith)
  have hlog : Real.log (2/r) = -(Real.log (r/2)) := by
    rw [show (2:ℝ)/r = (r/2)⁻¹ by field_simp, Real.log_inv]
  rw [hlog] at hE
  have hm : 0 < r/2 := by positivity
  calc
    _ = Real.exp (L*(99/100:ℝ)) := Real.rpow_def_of_pos hn0 _
    _ ≤ Real.exp (L+(k:ℝ)*Real.log (r/2)) := by
      apply Real.exp_le_exp.mpr
      linarith only [hE]
    _ = n*(r/2)^k := by rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hm,Real.exp_log hn0]
    _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)


theorem uniform_radius_exact_inputs_eventually (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (k : ℕ) (e : ℝ), 0 < k → e ≤ 1 →
      L^(-2/17:ℝ)/100 ≤ e → (k:ℝ) ≤ C*L^(12/17:ℝ)*Real.log L →
      let j := ⌈L⌉₊
      let t := e/(1000*(k:ℝ))
      let h := t/(j:ℝ)
      let r := h/(2*(j:ℝ))
      0 < j ∧ 0 < t ∧ t ≤ 1 ∧
        (k:ℝ)*Real.log (2/t) ≤ (j:ℝ)*Real.log (1+e^2/2) ∧
        (k:ℝ)*Real.log (4/h) ≤ (j:ℝ)*Real.log 2 ∧
        0 < r ∧ Real.log (2/r) ≤ 8*Real.log L := by
  filter_upwards [eventually_ge_atTop (max C 1600000),
    uniform_radius_entropy_eventually C 8 (1/40000) hC (by norm_num) (by norm_num)]
    with L hLmax hE k e hk he1 he hkG
  intro j t h r
  have LC : C ≤ L := (le_max_left _ _).trans hLmax
  have hLbig : 1600000 ≤ L := (le_max_right _ _).trans hLmax
  have hL : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have e0 : 0 < e := (by positivity : 0 < L^(-2/17:ℝ)/100).trans_le he
  have k0 : 0 < (k:ℝ) := by exact_mod_cast hk
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have Lj : L ≤ (j:ℝ) := Nat.le_ceil L
  have j0 : 0 < (j:ℝ) := L0.trans_le Lj
  have j1 : 1 ≤ (j:ℝ) := hL.trans Lj
  have jmax : (j:ℝ) ≤ 2*L := by
    have hh := Nat.ceil_lt_add_one L0.le
    change (j:ℝ) < L+1 at hh
    linarith
  have t0 : 0 < t := by dsimp [t]; positivity
  have t1 : t ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h0 : 0 < h := by dsimp [h]; positivity
  have r0 : 0 < r := by dsimp [r]; positivity
  have rh : r ≤ h/2 := div_le_div_of_nonneg_left h0.le (by norm_num) (by linarith)
  have ht : h ≤ t := div_le_self t0.le j1
  have hlog := Real.log_le_sub_one_of_pos L0
  have kmax : (k:ℝ) ≤ L^3 := by
    have hp : L^(12/17:ℝ) ≤ L := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (12/17:ℝ)≤1))
    calc
      _ ≤ C*L^(12/17:ℝ)*Real.log L := hkG
      _ ≤ L*L*L := by
        have := Real.log_nonneg hL
        gcongr
        linarith
      _ = _ := by ring
  have eL : (L⁻¹)/100 ≤ e := by
    have hpow : L^(-1:ℝ) ≤ L^(-2/17:ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    rw [Real.rpow_neg_one] at hpow
    linarith
  have rinv : 2/r ≤ L^7 := by
    apply (div_le_iff₀ r0).mpr
    have eq : r = e/(2000*(k:ℝ)*(j:ℝ)^2) := by dsimp [r,h,t]; ring
    rw [eq, ← mul_div_assoc]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ 16000*L^5 := by
        calc
          _ ≤ 2*(2000*(L^3)*(2*L)^2) := by gcongr
          _ = _ := by ring
      _ ≤ L^6/100 := by
        calc
          _ ≤ L/100 * L^5 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by ring
      _ = L^7*(L⁻¹/100) := by field_simp [L0.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left eL (by positivity)
  have rl : Real.log (2/r) ≤ 8*Real.log L := by
    have hh := Real.log_le_log (by positivity : 0 < 2/r) rinv
    rw [Real.log_pow] at hh
    linarith only [hh,Real.log_nonneg hL]
  have lt : Real.log (2/t) ≤ 8*Real.log L :=
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by norm_num) r0 (by linarith))).trans rl
  have lh : Real.log (4/h) ≤ 8*Real.log L := by
    apply le_trans _ rl
    apply Real.log_le_log (by positivity)
    rw [show (4:ℝ)/h = 2/(h/2) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) r0 rh
  have eSq : L^(13/17:ℝ)/10000 ≤ L*e^2 := by
    have hrp : (L^(-2/17:ℝ))^2 = L^(-4/17:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul L0.le]; norm_num
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ L^(-2/17:ℝ)/100) he 2
    rw [div_pow,hrp] at hsq
    calc
      _ = L*(L^(-4/17:ℝ)/100^2) := by
        nth_rw 2 [← Real.rpow_one L]
        rw [←mul_div_assoc,← Real.rpow_add L0]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq L0.le
  have hLowerLog (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
      x/2 ≤ Real.log (1+x) := by
    have q0 : 0 < 1+x := by linarith
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr q0)
    rw [Real.log_inv] at hh
    have hq : x/(1+x) ≤ Real.log (1+x) := by
      have hh' : x/(1+x) = 1-(1+x)⁻¹ := by field_simp [q0.ne']
      linarith
    exact (div_le_div_of_nonneg_left hx q0 (by linarith)).trans hq
  have small : e^2/2 ≤ 1 := by nlinarith only [sq_nonneg e,mul_le_mul_of_nonneg_left he1 e0.le,he1]
  have hlogP := hLowerLog (e^2/2) (by positivity) small
  have hlogQ : (1/2:ℝ) ≤ Real.log 2 := by convert hLowerLog 1 (by norm_num) (by norm_num) using 1 <;> norm_num
  refine ⟨by exact_mod_cast j0,t0,t1,?_,?_,r0,rl⟩
  · have hb := hE k t k0.le hkG t0 lt
    calc
      _ ≤ L^(13/17:ℝ)/40000 := by linarith
      _ ≤ L*(e^2/4) := by linarith only [eSq]
      _ ≤ (j:ℝ)*Real.log (1+e^2/2) := mul_le_mul Lj (by linarith only [hlogP]) (by positivity) j0.le
  · have hb := hE k (h/2) k0.le hkG (by positivity) (by simpa only [show (2:ℝ)/(h/2)=4/h by ring] using lh)
    rw [show (2:ℝ)/(h/2)=4/h by ring] at hb
    have hPow : L^(13/17:ℝ) ≤ L := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (13/17:ℝ)≤1))
    calc
      _ ≤ L/2 := by linarith only [hb,hPow,hL]
      _ = L*(1/2) := by ring
      _ ≤ _ := mul_le_mul Lj hlogQ (by norm_num) j0.le

end PSCC

