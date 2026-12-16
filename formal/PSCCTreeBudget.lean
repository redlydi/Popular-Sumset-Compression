import PSCCMerge
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PSCC
open Finset

/-- Exact expansion of the merger loss recurrence. -/
theorem dyadic_loss_expansion (h : ℕ → ℝ) (A B : ℝ) (D : ℕ)
    (h0 : h 0 ≤ 0) (step : ∀ j < D, h (j+1) ≤ 2*h j+A+B*(j+1)) :
    h D ≤ ∑ j ∈ range D, (2:ℝ)^(D-1-j)*(A+B*(j+1)) := by
  induction D with
  | zero => simpa using h0
  | succ D ih =>
    have H := ih fun j hj => step j (Nat.lt_succ_of_lt hj)
    have E : ∑ j ∈ range D, (2:ℝ)^(D+1-1-j)*(A+B*(j+1)) =
        2*∑ j ∈ range D, (2:ℝ)^(D-1-j)*(A+B*(j+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hh := mem_range.mp hj
      have eq : D+1-1-j = (D-1-j)+1 := by omega
      rw [eq,pow_succ]
      ring
    rw [sum_range_succ,E]
    have eq : D+1-1-D = 0 := by omega
    rw [eq,pow_zero,one_mul]
    linarith only [step D (Nat.lt_succ_self _), H]

theorem dyadic_plain_sum (D : ℕ) :
    (∑ j ∈ range D, (2:ℝ)^(D-1-j)) = (2:ℝ)^D-1 := by
  induction D with
  | zero => simp
  | succ D ih =>
    have E : ∑ j ∈ range D, (2:ℝ)^(D+1-1-j) =
      2*∑ j ∈ range D, (2:ℝ)^(D-1-j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hh := mem_range.mp hj
      rw [show D+1-1-j = (D-1-j)+1 by omega,pow_succ]
      ring
    rw [sum_range_succ,E,ih,show D+1-1-D=0 by omega,pow_zero,pow_succ]
    ring

theorem dyadic_loss_budget (h : ℕ → ℝ) (A B : ℝ) (D : ℕ)
    (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (h0 : h 0 ≤ 0) (step : ∀ j < D, h (j+1) ≤ 2*h j+A+B*(j+1)) :
    h D ≤ (A+2*B)*(2:ℝ)^D := by
  have H := dyadic_loss_expansion h A B D h0 step
  have weighted : (∑ j ∈ range D, (2:ℝ)^(D-1-j)*(B*(j+1))) ≤ 2*B*(2:ℝ)^D := by
    have H := binary_budget D B B0
    have scale : (∑ j ∈ range D, (2:ℝ)^(D-j)*(B*(j+1))) =
        2*∑ j ∈ range D, (2:ℝ)^(D-1-j)*(B*(j+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hh := mem_range.mp hj
      rw [show D-j=(D-1-j)+1 by omega,pow_succ]
      ring
    rw [scale] at H
    linarith only [H]
  have unweighted : (∑ j ∈ range D, (2:ℝ)^(D-1-j)*A) ≤ A*(2:ℝ)^D := by
    rw [← sum_mul,dyadic_plain_sum]
    exact (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) A0).trans_eq (mul_comm _ _)
  have E : (∑ j ∈ range D, (2:ℝ)^(D-1-j)*(A+B*(j+1))) =
      (∑ j ∈ range D, (2:ℝ)^(D-1-j)*A) +
      (∑ j ∈ range D, (2:ℝ)^(D-1-j)*(B*(j+1))) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => mul_add _ _ _
  rw [E] at H
  nlinarith only [H,weighted,unweighted]

/-- At the intermediate pruning step one may use the same coefficient one
    level later, before selecting the next merger. -/
theorem dyadic_pruned_loss_budget (h : ℕ → ℝ) (A B : ℝ) (D j : ℕ)
    (hD : j < D) (A0 : 0 ≤ A) (B0 : 0 ≤ B)
    (h0 : h 0 ≤ 0) (step : ∀ i < D, h (i+1) ≤ 2*h i+A+B*(i+1)) :
    h j+(A+B*(j+1))/2 ≤ (A+2*B)*(2:ℝ)^(j+1) := by
  have e := dyadic_loss_budget h A B j A0 B0 h0 (fun i hi => step i (hi.trans hD))
  have C : 0 ≤ A+2*B := by linarith
  have p := one_add_mul_le_pow (a := (1:ℝ)) (by norm_num) j
  have hp : (j:ℝ)+1 ≤ (2:ℝ)^j := by norm_num at p; simpa [add_comm] using p
  have hB := mul_le_mul_of_nonneg_left hp B0
  have hA := mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)) A0
  rw [pow_succ]
  nlinarith only [e,hB,hA,A0,mul_nonneg A0 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j),mul_nonneg B0 (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j)]

end PSCC
