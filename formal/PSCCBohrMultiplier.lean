import PSCC
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Group.AddChar
namespace PSCC
open Finset AddChar

/-- Uniform averaging acts diagonally on a finite additive character. -/
noncomputable def complexBohrAverage {G : Type*} [AddGroup G]
    (B : Finset G) (f : G → ℂ) (x : G) : ℂ :=
  (∑ z ∈ B, f (x-z))/(B.card:ℂ)

theorem bohr_character_eigen {G : Type*} [AddCommGroup G]
    (B : Finset G) (ψ : AddChar G ℂ) (x : G) :
    complexBohrAverage B ψ x = ψ x*((∑ z ∈ B, ψ (-z))/(B.card:ℂ)) := by
  unfold complexBohrAverage
  simp_rw [sub_eq_add_neg, map_add_eq_mul, ← mul_sum, mul_div_assoc]

/-- Every character near one on B has a multiplier near one by the same
    amount; this is the diagonal estimate before Parseval. -/
theorem bohr_multiplier_close {G : Type*} [AddCommGroup G]
    (B : Finset G) (ψ : AddChar G ℂ) (e : ℝ) (hB : B.Nonempty)
    (close : ∀ z ∈ B, ‖1-ψ (-z)‖ ≤ e) :
    ‖1-(∑ z ∈ B, ψ (-z))/(B.card:ℂ)‖ ≤ e := by
  have Bp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have Bnz : (B.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hB).ne'
  have eq : 1-(∑ z ∈ B, ψ (-z))/(B.card:ℂ) =
      (∑ z ∈ B, (1-ψ (-z)))/(B.card:ℂ) := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
    field_simp
  rw [eq,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ Bp).mpr
  calc
    _ ≤ ∑ z ∈ B, ‖1-ψ (-z)‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ B, e := sum_le_sum close
    _ = _ := by simp [mul_comm]

end PSCC
