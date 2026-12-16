import PSCC
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
namespace PSCC
open Finset

/-- Finite expansion of a Riesz product: vanishing of every nonempty
subset moment leaves exactly the constant term. -/
theorem riesz_product_sum {ι D : Type*} (L : Finset ι) (D0 : Finset D)
    (b : ι → D → ℝ)
    (orth : ∀ T ⊆ L, T.Nonempty → (∑ d ∈ D0, ∏ i ∈ T, b i d) = 0) :
    (∑ d ∈ D0, ∏ i ∈ L, (1 + b i d)) = (D0.card : ℝ) := by
  classical
  simp_rw [prod_one_add]
  rw [sum_comm, sum_eq_single (∅ : Finset ι)]
  · simp
  · intro T hT hn
    exact orth T (mem_powerset.mp hT) (nonempty_iff_ne_empty.mpr hn)
  · simp

/-- Logarithmic mean bound with any known upper bound on the mean. -/
theorem spectral_log_mean {D : Type*} (U : Finset D) (p : D → ℝ) (A : ℝ)
    (hA : 0 < A) (hp : ∀ d ∈ U, 0 < p d) (hm : ∑ d ∈ U, p d ≤ A * U.card) :
    (∑ d ∈ U, Real.log (p d)) ≤ (U.card : ℝ) * Real.log A := by
  have hp' (d : D) (hd : d ∈ U) :
      Real.log (p d) ≤ Real.log A + (p d / A - 1) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos (hp d hd) hA)
    rw [Real.log_div (hp d hd).ne' hA.ne'] at hh
    linarith
  have hb := sum_le_sum hp'
  simp_rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at hb
  simp_rw [div_eq_mul_inv] at hb
  rw [← sum_mul, ← div_eq_mul_inv] at hb
  have hdiv : (∑ d ∈ U, p d) / A ≤ U.card := by
    exact (div_le_iff₀ hA).mpr (by simpa [mul_comm] using hm)
  linarith only [hb, hdiv]

end PSCC


namespace PSCC

theorem spectral_log_one_add_lower (z : ℝ) (hz : |z| ≤ 1/2) :
    z - z^2 ≤ Real.log (1+z) := by
  let f (z : ℝ) := Real.log (1+z) - z + z^2
  let g (z : ℝ) := z*(1+2*z)/(1+z)
  have hd (x : ℝ) (hx : -(1/2:ℝ) ≤ x) : HasDerivAt f (g x) x := by
    have hh : 0 < 1+x := by linarith
    have hlog := (Real.hasDerivAt_log hh.ne').comp x ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x))
    have hh' := (hlog.sub (hasDerivAt_id x)).add ((hasDerivAt_id x).pow 2)
    convert hh' using 1
    simp only [Function.comp_apply, zero_add, mul_one, pow_one]
    dsimp [g]
    field_simp [hh.ne'];
    ring
  have hp : MonotoneOn f (Set.Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1/2)) (f' := g)
    · exact fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (by linarith [(interior_subset hx).1])).hasDerivWithinAt
    · intro x hx
      have hh : 0 ≤ x := (interior_subset hx).1
      dsimp [g]
      positivity
  have hn : AntitoneOn f (Set.Icc (-(1/2:ℝ)) 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-(1/2:ℝ)) 0) (f' := g)
    · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt
    · intro x hx
      have hh : x ∈ Set.Icc (-(1/2:ℝ)) 0 := interior_subset hx
      unfold g
      apply div_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonpos_of_nonneg hh.2 (by linarith [hh.1])
      · linarith [hh.1]
  obtain ⟨hl,hu⟩ := abs_le.mp hz
  have hf : f 0 ≤ f z := by
    rcases le_total 0 z with h | h
    · exact hp (by constructor <;> norm_num) ⟨h,hu⟩ h
    · exact hn ⟨hl,h⟩ (by constructor <;> norm_num) h
  have h0 : f 0 = 0 := by simp [f]
  rw [h0] at hf
  dsimp [f] at hf
  linarith

end PSCC


namespace PSCC
open Finset

/-- Finite Chang cardinality estimate from vanishing nonempty Riesz moments
and the individual positive means on the target subset. -/
theorem spectral_dissociated_card_bound {ι D : Type*}
    (L : Finset ι) (D0 U : Finset D) (b : ι → D → ℝ)
    (hU : U.Nonempty) (subU : U ⊆ D0)
    (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (bound : ∀ i ∈ L, ∀ d ∈ D0, |b i d| ≤ 1)
    (mean : ∀ i ∈ L, t * (U.card : ℝ) ≤ ∑ d ∈ U, b i d)
    (orth : ∀ T ⊆ L, T.Nonempty → (∑ d ∈ D0, ∏ i ∈ T, (t/2)*b i d) = 0) :
    (L.card : ℝ)*t^2/4 ≤ Real.log ((D0.card : ℝ) / U.card) := by
  let p (d : D) : ℝ := ∏ i ∈ L, (1+(t/2)*b i d)
  have hc : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  have hD : (0:ℝ) < D0.card := by exact_mod_cast card_pos.mpr (hU.mono subU)
  have hfactor (i : ι) (hi : i ∈ L) (d : D) (hd : d ∈ D0) :
      |(t/2)*b i d| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ t/2)]
    nlinarith [mul_le_mul_of_nonneg_left (bound i hi d hd) (by linarith : 0 ≤ t/2)]
  have hpos (d : D) (hd : d ∈ D0) : 0 < p d := by
    apply prod_pos
    intro i hi
    linarith [(abs_le.mp (hfactor i hi d hd)).1]
  have hmass : (∑ d ∈ D0, p d) = D0.card :=
    riesz_product_sum L D0 (fun i d => (t/2)*b i d) orth
  have hlogs := spectral_log_mean U p _ (div_pos hD hc)
    (fun d hd => hpos d (subU hd)) (by
      rw [div_mul_cancel₀ _ hc.ne', ← hmass]
      exact sum_le_sum_of_subset_of_nonneg subU (fun d hd _ => (hpos d hd).le))
  have hl (i : ι) (hi : i ∈ L) :
      (U.card : ℝ)*t^2/4 ≤ ∑ d ∈ U, Real.log (1+(t/2)*b i d) := by
    have hh (d : D) (hd : d ∈ U) :
        (t/2)*b i d - t^2/4 ≤ Real.log (1+(t/2)*b i d) := by
      have hz := bound i hi d (subU hd)
      have hs : (b i d)^2 ≤ 1 := by
        have hsq := mul_le_mul hz hz (abs_nonneg _) zero_le_one
        simpa [← sq, sq_abs] using hsq
      have hs' := mul_le_mul_of_nonneg_left hs (sq_nonneg (t/2))
      nlinarith only [hs', spectral_log_one_add_lower _ (hfactor i hi d (subU hd))]
    have hsum := sum_le_sum hh
    rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
    have hh' := mul_le_mul_of_nonneg_left (mean i hi) (show 0 ≤ t/2 by linarith)
    nlinarith only [hsum, hh']
  have htotal := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, sum_comm] at htotal
  have hrewrite (d : D) (hd : d ∈ U) :
      (∑ i ∈ L, Real.log (1+(t/2)*b i d)) = Real.log (p d) := by
    symm
    apply Real.log_prod
    intro i hi
    exact (show 0 < 1+(t/2)*b i d by linarith [(abs_le.mp (hfactor i hi d (subU hd))).1]).ne'
  rw [sum_congr rfl hrewrite] at htotal
  apply (mul_le_mul_right hc).mp
  calc
    _ = _ := by
      show (L.card : ℝ)*t^2/4 * (U.card : ℝ) = (L.card : ℝ)*((U.card : ℝ)*t^2/4)
      ring
    _ ≤ Real.log ((D0.card : ℝ) / U.card) * U.card := by
      rw [mul_comm (Real.log _)]
      exact htotal.trans hlogs

end PSCC

