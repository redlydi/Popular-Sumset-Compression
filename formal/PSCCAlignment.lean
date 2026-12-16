import PSCCResonance
import PSCCFourierCoefficient

namespace PSCC
open Finset MeasureTheory AddCircle
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Exact quantitative alignment bound for the continuous Haar experiment
    in §3 of the PSCC paper, before its asymptotic parameter substitution. -/
theorem torus_alignment_measure (D R : ℕ) (u : Fin D → ℤ)
    (theta : Fin D → UnitAddCircle) (q : ℝ)
    (hq : 0 < q) (small : q ≤ 1/2) (hR : 0 < R)
    (indep : shortIndependent (R:ℤ) u) :
    q^D - (D:ℝ)*(2/(q*(R:ℝ))) ≤
      (volume : Measure UnitAddCircle).real
        {x | ∀ i, ‖(u i) • x-theta i‖ ≤ q} := by
  classical
  let f : C(UnitAddCircle, ℂ) :=
    ⟨fun x => (torusTent q x : ℂ), Complex.continuous_ofReal.comp (torusTent_continuous q)⟩
  let c (n : ℤ) := (fourierCoeff f n).re
  have coeff (n : ℤ) : fourierCoeff f n = (c n : ℂ) :=
    (torusTent_fourierCoeff_real_nonneg q hq small n).1
  have cn (n : ℤ) : 0 ≤ c n := (torusTent_fourierCoeff_real_nonneg q hq small n).2
  have c0 : c 0 = q := by
    unfold c
    rw [show fourierCoeff f 0 = (q:ℂ) from torusTent_fourierCoeff_zero q hq small]
    simp
  have bound (n : ℤ) (hn : n ≠ 0) : ‖fourierCoeff f n‖ ≤ (1/q)/((n:ℝ)^2) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm] using torusTent_fourierCoeff_norm_le q hq small n hn
  have summ : Summable (fourierCoeff f) := inverse_square_coefficient_summable _ q bound
  have f0 : f 0 = 1 := by simp [f,torusTent]
  have bc (n : ℤ) (hn : n ≠ 0) : c n ≤ (1/q)/((n:ℝ)^2) :=
    (Complex.re_le_norm _).trans (bound n hn)
  have lower := torus_alignment_integral_bound D u theta (R:ℤ) indep f c
    (2/(q*(R:ℝ))) coeff summ cn (torus_coeff_partial_mass f c summ coeff f0 cn)
    (finite_inverse_square_coefficient_tail c q hq R hR bc)
  rw [c0] at lower
  let g (i : Fin D) (x : UnitAddCircle) := torusTent q ((u i) • x-theta i)
  let A (i : Fin D) := {x : UnitAddCircle | ‖(u i) • x-theta i‖ ≤ q}
  have cg (i : Fin D) : Continuous (g i) := (torusTent_continuous q).comp
    ((continuous_id.zsmul _).sub continuous_const)
  have meas : MeasurableSet {x : UnitAddCircle | ∀ i ∈ (univ : Finset (Fin D)), x ∈ A i} := by
    have H : ∀ i, MeasurableSet (A i) := fun i =>
      measurableSet_le (((continuous_id.zsmul (u i)).sub
        continuous_const).norm.measurable) measurable_const
    have eq : {x : UnitAddCircle | ∀ i ∈ (univ : Finset (Fin D)), x ∈ A i} = ⋂ i, A i := by
      ext x
      simp
    rw [eq]
    exact MeasurableSet.iInter H
  have int : Integrable (fun x : UnitAddCircle => ∏ i, g i x) :=
    (continuous_finset_prod _ (fun i _ => cg i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh : (∫ x : UnitAddCircle, ∏ i, f ((u i) • x-theta i)).re =
      ∫ x : UnitAddCircle, ∏ i, g i x := by
    have eqF : (fun x : UnitAddCircle => ∏ i, f ((u i) • x-theta i)) =
        fun x => ((∏ i, g i x : ℝ) : ℂ) := by
      funext x
      simp only [Complex.ofReal_prod, f, g, ContinuousMap.coe_mk]
    rw [eqF]
    have he := integral_ofReal (𝕜 := ℂ) (μ := (volume : Measure UnitAddCircle))
      (f := fun x => ∏ i, g i x)
    exact (congrArg Complex.re he).trans (Complex.ofReal_re _)
  rw [hh] at lower
  have align := alignment_measure_ge_integral (volume : Measure UnitAddCircle)
    univ A g meas int
    (fun i _ x => torusTent_bounds q hq ((u i) • x-theta i))
    (fun i _ x hx => torusTent_support q hq ((u i) • x-theta i) (le_of_not_ge hx))
  exact lower.trans (by simpa [A] using align)

end

end PSCC
namespace PSCC
open MeasureTheory

/-- The convenient half-main-term estimate used once the Fourier tail
    is at most half the zero-mode contribution. -/
theorem torus_alignment_half (D R : ℕ) (u : Fin D → ℤ)
    (theta : Fin D → UnitAddCircle) (q : ℝ)
    (hq : 0 < q) (small : q ≤ 1/2) (hR : 0 < R)
    (indep : shortIndependent (R:ℤ) u)
    (scale : 4*(D:ℝ) ≤ (R:ℝ)*q^(D+1)) :
    q^D/2 ≤ (volume : Measure UnitAddCircle).real
      {x | ∀ i, ‖(u i) • x-theta i‖ ≤ q} := by
  refine le_trans ?_ (torus_alignment_measure D R u theta q hq small hR indep)
  have Rpos : (0:ℝ) < R := by exact_mod_cast hR
  have h : (D:ℝ)*(2/(q*(R:ℝ))) ≤ q^D/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (mul_pos hq Rpos)).mpr
    rw [pow_succ] at scale
    linarith only [scale]
  linarith only [h]

end PSCC
namespace PSCC
open MeasureTheory

/-- Exponential parameter certificate for the half-main-term estimate.
    This is convenient when the width is specified by a lower bound and
    the cutoff by an upper bound on the resulting error exponent. -/
theorem torus_alignment_from_exponents (D R : ℕ) (u : Fin D → ℤ)
    (theta : Fin D → UnitAddCircle) (q b L : ℝ)
    (hq : 0 < q) (small : q ≤ 1/2) (hR : 0 < R)
    (indep : shortIndependent (R:ℤ) u)
    (width : Real.exp (-b) ≤ q)
    (cutoff : Real.exp L ≤ (R:ℝ))
    (budget : 4*(D:ℝ) ≤ Real.exp (L-(D+1:ℝ)*b)) :
    Real.exp (-(D:ℝ)*b)/2 ≤ (volume : Measure UnitAddCircle).real
      {x | ∀ i, ‖(u i) • x-theta i‖ ≤ q} := by
  have pwr (k : ℕ) : Real.exp (-(k:ℝ)*b) ≤ q^k := by
    have H := pow_le_pow_left₀ (Real.exp_pos (-b)).le width k
    rw [← Real.exp_nat_mul] at H
    simpa [mul_neg,neg_mul] using H
  have expEq : Real.exp (L-(D+1:ℝ)*b) =
      Real.exp L * Real.exp (-((D+1:ℕ):ℝ)*b) := by
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have scale : 4*(D:ℝ) ≤ (R:ℝ)*q^(D+1) := by
    refine budget.trans ?_
    rw [expEq]
    exact mul_le_mul cutoff (pwr (D+1)) (Real.exp_pos _).le (by positivity)
  exact (div_le_div_of_nonneg_right (pwr D) (by norm_num)).trans
    (torus_alignment_half D R u theta q hq small hR indep scale)

end PSCC
