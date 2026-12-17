import PSCC
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp

namespace PSCC
open MeasureTheory intervalIntegral

noncomputable def realTent (q x : ℝ) : ℝ := max (1 - |x|/q) 0

theorem realTent_continuous (q : ℝ) : Continuous (realTent q) := by
  unfold realTent
  exact (continuous_const.sub (continuous_abs.div_const q)).max continuous_const

theorem realTent_outer (q : ℝ) (hq : 0 < q) (x : ℝ) (hx : q ≤ |x|) :
    realTent q x = 0 := by
  apply max_eq_right
  have ht : 1 ≤ |x| / q := (le_div_iff₀ hq).mpr (by simpa using hx)
  linarith

theorem realTent_inner (q : ℝ) (hq : 0 < q) (x : ℝ) (hx : |x| ≤ q) :
    realTent q x = 1 - |x| / q := by
  apply max_eq_left
  have ht : |x| / q ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using hx)
  linarith

theorem realTent_integral (q : ℝ) (hq : 0 < q) :
    (∫ x in -q..q, realTent q x) = q := by
  have hi {a b : ℝ} : IntervalIntegrable (realTent q) volume a b :=
    (realTent_continuous q).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi (a := -q) (b := 0)) (hi (a := 0) (b := q))]
  have hl : (∫ x in -q..0, realTent q x) = ∫ x in (0 : ℝ)..q, realTent q x := by
    have e : (∫ x in (0 : ℝ)..q, realTent q (-x)) = ∫ x in -q..0, realTent q x := by
      simpa only [neg_zero] using
        (integral_comp_neg (f := realTent q) (a := 0) (b := q))
    rw [← e]
    simp [realTent, abs_neg]
  have hr : (∫ x in (0 : ℝ)..q, realTent q (q-x)) = ∫ x in (0 : ℝ)..q, realTent q x := by
    simpa only [sub_self, sub_zero] using
      (integral_comp_sub_left (f := realTent q) (a := 0) (b := q) q)
  have he : (∫ x in (0 : ℝ)..q, realTent q x + realTent q (q-x)) = ∫ _ in (0 : ℝ)..q, (1:ℝ) := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hq.le] at hx
    change realTent q x + realTent q (q-x) = 1
    have h1 : |x| = x := abs_of_nonneg hx.1
    have h2 : |q-x| = q-x := abs_of_nonneg (sub_nonneg.mpr hx.2)
    rw [realTent_inner q hq x (by simpa [h1] using hx.2),
      realTent_inner q hq (q-x) (by rw [h2]; linarith [hx.1]), h1, h2]
    field_simp [hq.ne']
  have hi2 : IntervalIntegrable (fun x => realTent q (q-x)) volume 0 q :=
    ((realTent_continuous q).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [integral_add hi hi2,
    hr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at he
  rw [hl]
  exact he

end PSCC

namespace PSCC
open MeasureTheory intervalIntegral

noncomputable def torusTent (q : ℝ) (x : UnitAddCircle) : ℝ := max (1-‖x‖/q) 0

theorem torusTent_continuous (q : ℝ) : Continuous (torusTent q) := by
  unfold torusTent
  exact (continuous_const.sub (continuous_norm.div_const q)).max continuous_const

theorem torusTent_bounds (q : ℝ) (hq : 0 < q) (x : UnitAddCircle) :
    0 ≤ torusTent q x ∧ torusTent q x ≤ 1 := by
  unfold torusTent
  exact ⟨le_max_right _ _,max_le (by linarith [div_nonneg (norm_nonneg x) hq.le]) zero_le_one⟩

theorem torusTent_support (q : ℝ) (hq : 0 < q) (x : UnitAddCircle)
    (hx : q ≤ ‖x‖) : torusTent q x = 0 := by
  unfold torusTent
  apply max_eq_right
  have h := (le_div_iff₀ hq).mpr (show (1:ℝ)*q ≤ ‖x‖ by simpa using hx)
  linarith

theorem torusTent_coe (q x : ℝ) (hx : |x| ≤ 1/2) :
    torusTent q (x : UnitAddCircle) = realTent q x := by
  unfold torusTent realTent
  have hnorm := (AddCircle.norm_coe_eq_abs_iff (1:ℝ) (x := x) (by norm_num)).mpr
    (by simpa using hx)
  rw [hnorm]

/-- The constant Fourier coefficient of the actual torus tent. -/
theorem torusTent_integral (q : ℝ) (hq : 0 < q) (small : q ≤ 1/2) :
    (∫ x, torusTent q x) = q := by
  have eq := UnitAddCircle.intervalIntegral_preimage (-(1/2:ℝ)) (torusTent q)
  have he : (-(1/2:ℝ))+1 = 1/2 := by norm_num
  rw [he] at eq
  rw [← eq]
  have congr : (∫ x in -(1/2:ℝ)..1/2, torusTent q (x : UnitAddCircle)) =
      ∫ x in -(1/2:ℝ)..1/2, realTent q x := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
    exact torusTent_coe q x (abs_le.mpr hx)
  rw [congr]
  have hi {a b : ℝ} : IntervalIntegrable (realTent q) volume a b :=
    (realTent_continuous q).intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals (hi (a := -(1/2:ℝ)) (b := -q))
    (hi (a := -q) (b := 1/2))]
  rw [← integral_add_adjacent_intervals (hi (a := -q) (b := q)) (hi (a := q) (b := 1/2))]
  have left : (∫ x in -(1/2:ℝ)..-q, realTent q x) = 0 := by
    calc
      _ = ∫ _x in -(1/2:ℝ)..-q, (0:ℝ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le (neg_le_neg small)] at hx
        exact realTent_outer q hq x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2])
      _ = _ := by simp
  have right : (∫ x in q..(1/2:ℝ), realTent q x) = 0 := by
    calc
      _ = ∫ _x in q..(1/2:ℝ), (0:ℝ) := by
        apply integral_congr
        intro x hx
        rw [Set.uIcc_of_le small] at hx
        exact realTent_outer q hq x (by rw [abs_of_nonneg (hq.le.trans hx.1)]; exact hx.1)
      _ = _ := by simp
  rw [left,right,realTent_integral q hq,add_zero,zero_add]

end PSCC
