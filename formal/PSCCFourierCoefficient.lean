import PSCCTent
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
namespace PSCC
open MeasureTheory intervalIntegral

theorem realTent_cos_integral (q t : ℝ) (hq : 0 < q) (ht : t ≠ 0) :
    (∫ x in -q..q, realTent q x * Real.cos (t*x)) =
      2 * (1 - Real.cos (t*q)) / (q*t^2) := by
  let f (x : ℝ) := realTent q x * Real.cos (t*x)
  have hc : Continuous f :=
    (realTent_continuous q).mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-q) 0)
    (hc.intervalIntegrable 0 q)]
  have he : (∫ x in -q..0, f x) = ∫ x in (0:ℝ)..q, f x := by
    have hh := integral_comp_neg (f := f) (a := 0) (b := q)
    rw [neg_zero] at hh
    rw [← hh]
    simp [f, realTent, abs_neg, mul_neg, Real.cos_neg]
  have hr : (∫ x in (0:ℝ)..q, f x) =
      ∫ x in (0:ℝ)..q, (1-x/q)*Real.cos (t*x) := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hq.le] at hx
    change realTent q x * Real.cos (t*x) = _
    rw [realTent_inner q hq x ((abs_of_nonneg hx.1).trans_le hx.2), abs_of_nonneg hx.1]
  let g (x : ℝ) := (1-x/q)*Real.sin (t*x)/t - Real.cos (t*x)/(q*t^2)
  have hd (x : ℝ) : HasDerivAt g ((1-x/q)*Real.cos (t*x)) x := by
    have hlin : HasDerivAt (fun y : ℝ => t*y) t x := by
      simpa only [mul_one] using (hasDerivAt_id x).const_mul t
    have hs := (Real.hasDerivAt_sin (t*x)).comp x hlin
    have hc' := (Real.hasDerivAt_cos (t*x)).comp x hlin
    have hx := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).div_const q)
    convert (((hx.mul hs).div_const t).sub (hc'.div_const (q*t^2))) using 1
    simp only [Function.comp_apply, mul_one, zero_sub]
    field_simp [hq.ne', ht];
    ring
  have hh : (∫ x in (0:ℝ)..q, (1-x/q)*Real.cos (t*x)) = g q - g 0 :=
    integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (((continuous_const.sub (continuous_id.div_const q)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
  change (∫ x in -q..0, f x) + (∫ x in (0:ℝ)..q, f x) = _
  rw [he, hr, hh]
  simp [g, hq.ne', ht]
  ring

end PSCC

namespace PSCC
open MeasureTheory intervalIntegral

theorem realTent_sin_integral (q t : ℝ) :
    (∫ x in -q..q, realTent q x * Real.sin (t*x)) = 0 := by
  let f (x : ℝ) := realTent q x * Real.sin (t*x)
  have hc : Continuous f :=
    (realTent_continuous q).mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable (-q) 0)
    (hc.intervalIntegrable 0 q)]
  change (∫ x in -q..0, f x) + (∫ x in (0:ℝ)..q, f x) = 0
  have hh := integral_comp_neg (f := f) (a := 0) (b := q)
  rw [neg_zero] at hh
  have ht : (∫ x in (0:ℝ)..q, f (-x)) = ∫ x in (0:ℝ)..q, -f x := by
    apply integral_congr
    intro x _
    simp [f, realTent, abs_neg, mul_neg, Real.sin_neg]
  rw [ht, intervalIntegral.integral_neg] at hh
  rw [← hh, neg_add_cancel]

theorem realTent_cos_integral_abs_le (q t : ℝ) (hq : 0 < q) (ht : t ≠ 0) :
    |∫ x in -q..q, realTent q x * Real.cos (t*x)| ≤ 4 / (q*t^2) := by
  rw [realTent_cos_integral q t hq ht, abs_of_nonneg]
  · gcongr
    linarith [Real.neg_one_le_cos (t*q)]
  · exact div_nonneg (by linarith [Real.cos_le_one (t*q)]) (by positivity)

end PSCC


namespace PSCC
open MeasureTheory intervalIntegral

theorem realTent_exp_integral (q t : ℝ) (hq : 0 < q) (ht : t ≠ 0) :
    (∫ x in -q..q, (realTent q x : ℂ) * Complex.exp (Complex.I * ((t*x : ℝ) : ℂ))) =
      ((2 * (1 - Real.cos (t*q)) / (q*t^2) : ℝ) : ℂ) := by
  let f (x : ℝ) := (realTent q x : ℂ) * Complex.exp (Complex.I * ((t*x : ℝ) : ℂ))
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp (realTent_continuous q)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hq' : -q ≤ q := by linarith
  have hi : IntervalIntegrable f volume (-q) q := hc.intervalIntegrable (-q) q
  have hf := hi.1
  apply Complex.ext
  · have hh : (∫ x in -q..q, (f x).re) = (∫ x in -q..q, f x).re := by
      simp only [intervalIntegral.integral_of_le hq']
      exact integral_re hf
    change (∫ x in -q..q, f x).re = _
    rw [← hh]
    have hfun (x : ℝ) : (f x).re = realTent q x * Real.cos (t*x) := by
      simp [f, Complex.mul_re, Complex.exp_re, Complex.mul_im]
    simp_rw [hfun]
    simpa only [Complex.ofReal_re] using realTent_cos_integral q t hq ht
  · have hh : (∫ x in -q..q, (f x).im) = (∫ x in -q..q, f x).im := by
      simp only [intervalIntegral.integral_of_le hq']
      exact integral_im hf
    change (∫ x in -q..q, f x).im = _
    rw [← hh]
    have hfun (x : ℝ) : (f x).im = realTent q x * Real.sin (t*x) := by
      simp [f, Complex.mul_re, Complex.exp_im, Complex.mul_im]
    simp_rw [hfun]
    simpa only [Complex.ofReal_im] using realTent_sin_integral q t

end PSCC

namespace PSCC
open MeasureTheory intervalIntegral

theorem torusTent_fourierCoeff (q : ℝ) (hq : 0 < q) (small : q ≤ 1/2)
    (n : ℤ) (hn : n ≠ 0) :
    fourierCoeff (fun x : UnitAddCircle => (torusTent q x : ℂ)) n =
      ((2 * (1 - Real.cos (-(2 * Real.pi * n) * q)) /
        (q * (-(2 * Real.pi * n))^2) : ℝ) : ℂ) := by
  let t : ℝ := -(2*Real.pi*n)
  have ht : t ≠ 0 := neg_ne_zero.mpr (mul_ne_zero
    (mul_ne_zero (by norm_num) Real.pi_ne_zero) (Int.cast_ne_zero.mpr hn))
  rw [fourierCoeff_eq_intervalIntegral _ _ (-(1/2:ℝ))]
  norm_num only [one_div_one, one_smul,
    show -(1/2:ℝ) + 1 = 1/2 by norm_num]
  let f (x : ℝ) := (realTent q x : ℂ) * Complex.exp (Complex.I * ((t*x : ℝ) : ℂ))
  have he : (∫ x in -(1/2:ℝ)..1/2, @fourier 1 (-n) (x : UnitAddCircle) •
    (torusTent q (x : UnitAddCircle) : ℂ)) = ∫ x in -(1/2:ℝ)..1/2, f x := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
    change @fourier 1 (-n) (x : UnitAddCircle) • (torusTent q (x : UnitAddCircle) : ℂ) = f x
    rw [torusTent_coe q x (abs_le.mpr hx)]
    simp only [fourier_coe_apply, smul_eq_mul, Complex.ofReal_one, div_one]
    rw [mul_comm]
    unfold f t
    push_cast
    congr 2
    ring
  rw [he]
  have hc : Continuous f :=
    (Complex.continuous_ofReal.comp (realTent_continuous q)).mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))
  have hi {a b : ℝ} : IntervalIntegrable f volume a b := hc.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi (a := -(1/2:ℝ)) (b := -q))
    (hi (a := -q) (b := 1/2))]
  rw [← integral_add_adjacent_intervals (hi (a := -q) (b := q)) (hi (a := q) (b := 1/2))]
  have left : (∫ x in -(1/2:ℝ)..-q, f x) = 0 := by
    calc
      _ = ∫ _x in -(1/2:ℝ)..-q, (0:ℂ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le (neg_le_neg small)] at hx
        have h := realTent_outer q hq x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
        simp [f, h]
      _ = _ := by simp
  have right : (∫ x in q..(1/2:ℝ), f x) = 0 := by
    calc
      _ = ∫ _x in q..(1/2:ℝ), (0:ℂ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le small] at hx
        have h := realTent_outer q hq x (by rw [abs_of_nonneg (hq.le.trans hx.1)]; exact hx.1)
        simp [f, h]
      _ = _ := by simp
  rw [left,right,add_zero,zero_add]
  exact realTent_exp_integral q t hq ht

end PSCC


namespace PSCC
open MeasureTheory

theorem torusTent_fourierCoeff_zero (q : ℝ) (hq : 0 < q) (small : q ≤ 1/2) :
    fourierCoeff (fun x : UnitAddCircle => (torusTent q x : ℂ)) 0 = (q : ℂ) := by
  have hm : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]
  simp only [fourierCoeff, neg_zero, fourier_zero, one_smul]
  rw [← hm, integral_complex_ofReal, torusTent_integral q hq small]

theorem torusTent_fourierCoeff_real_nonneg (q : ℝ) (hq : 0 < q) (small : q ≤ 1/2) (n : ℤ) :
    let a := fourierCoeff (fun x : UnitAddCircle => (torusTent q x : ℂ)) n
    a = (a.re : ℂ) ∧ 0 ≤ a.re := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    rw [torusTent_fourierCoeff_zero q hq small, Complex.ofReal_re]
    exact ⟨rfl, hq.le⟩
  · rw [torusTent_fourierCoeff q hq small n hn, Complex.ofReal_re]
    refine ⟨rfl, div_nonneg ?_ (by positivity)⟩
    linarith [Real.cos_le_one (-(2 * Real.pi * n) * q)]

theorem torusTent_fourierCoeff_norm_le (q : ℝ) (hq : 0 < q) (small : q ≤ 1/2)
    (n : ℤ) (hn : n ≠ 0) :
    ‖fourierCoeff (fun x : UnitAddCircle => (torusTent q x : ℂ)) n‖ ≤ 1 / (q * (n:ℝ)^2) := by
  have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hp : (1:ℝ) ≤ Real.pi^2 := by nlinarith [Real.one_le_pi_div_two]
  have hm := mul_le_mul_of_nonneg_right hp (show 0 ≤ q * (n:ℝ)^2 by positivity)
  have he (x : ℝ) : q * (-(2 * Real.pi * x))^2 = 4 * (Real.pi^2 * (q*x^2)) := by ring
  have hk : 4 * (q * (n:ℝ)^2) ≤ 1 * (q * (-(2 * Real.pi * (n:ℝ)))^2) := by
    rw [he]
    linarith only [hm]
  have hfreq : -(2 * Real.pi * (n:ℝ)) ≠ 0 := neg_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hnR)
  have ht : 0 < q * (-(2 * Real.pi * (n:ℝ)))^2 := mul_pos hq (sq_pos_of_ne_zero hfreq)
  have ht' : 0 < q * (n:ℝ)^2 := by positivity
  have hn' := (torusTent_fourierCoeff_real_nonneg q hq small n).2
  rw [torusTent_fourierCoeff q hq small n hn, Complex.ofReal_re] at hn'
  rw [torusTent_fourierCoeff q hq small n hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn']
  calc
    _ ≤ 4 / (q * (-(2 * Real.pi * (n:ℝ)))^2) := by
      exact div_le_div_of_nonneg_right
        (by linarith [Real.neg_one_le_cos (-(2 * Real.pi * n) * q)]) ht.le
    _ ≤ _ := (div_le_div_iff₀ ht ht').mpr hk

end PSCC
