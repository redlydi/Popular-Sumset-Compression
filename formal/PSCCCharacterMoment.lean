import PSCC
import PSCCDissociation
import PSCCRiesz
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

private theorem addChar_finset_sum {G A : Type*} [AddCommMonoid G] [CommMonoid A]
    (ψ : AddChar G A) {ι : Type*} (S : Finset ι) (f : ι → G) :
    ψ (∑ i ∈ S, f i) = ∏ i ∈ S, ψ (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [sum_insert hi, prod_insert hi, map_add_eq_mul, ih]

/-- Every mixed, nonempty real-part moment of a dissociated set of cyclic
characters vanishes, with arbitrary complex amplitudes. -/
theorem zmod_dissociated_character_moment {N : ℕ} [NeZero N]
    (T : Finset (ZMod N)) (hT : T.Nonempty) (hD : AddDissociated (T : Set (ZMod N)))
    (v : ZMod N → ℂ) :
    (∑ d : ZMod N, ∏ i ∈ T, (v i * ZMod.stdAddChar (i*d)).re) = 0 := by
  classical
  let ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  let a (i : ZMod N) := v i / 2
  let b (i : ZMod N) := conj (v i) / 2
  have hc (z : ZMod N) : conj (ψ z) = ψ (-z) := by
    rw [map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj (ZMod.toCircle z)).symm
  have ht (d : ZMod N) (i : ZMod N) :
      (((v i * ψ (i*d)).re : ℝ) : ℂ) =
        a i * ψ (i*d) + b i * ψ ((-i)*d) := by
    rw [Complex.re_eq_add_conj, map_mul (starRingEnd ℂ), hc, neg_mul]
    dsimp [a,b]
    ring
  have hpoint (d : ZMod N) :
      (∏ i ∈ T, (((v i * ψ (i*d)).re : ℝ) : ℂ)) =
        ∑ S ∈ T.powerset, ((∏ i ∈ S, a i) * ∏ i ∈ T \ S, b i) *
          ψ (((∑ i ∈ S, i) - ∑ i ∈ T \ S, i) * d) := by
    simp_rw [ht, prod_add]
    apply sum_congr rfl
    intro S _
    rw [prod_mul_distrib, prod_mul_distrib, ← addChar_finset_sum, ← addChar_finset_sum,
      ← sum_mul, ← sum_mul, sum_neg_distrib]
    rw [sub_eq_add_neg, add_mul, map_add_eq_mul]
    ring
  have hzero (S : Finset (ZMod N)) (hS : S ∈ T.powerset) :
      (∑ i ∈ S, i) - (∑ i ∈ T \ S, i) ≠ 0 := by
    intro hz
    have hs : S ⊆ T := mem_powerset.mp hS
    have eq : S = T \ S := hD hs sdiff_subset (sub_eq_zero.mp hz)
    obtain ⟨i, hi⟩ := hT
    by_cases h : i ∈ S
    · have hh : i ∈ T \ S := eq ▸ h
      exact (mem_sdiff.mp hh).2 h
    · have hh : i ∈ T \ S := mem_sdiff.mpr ⟨hi,h⟩
      exact h (eq.symm ▸ hh)
  have he : (∑ d : ZMod N, ∏ i ∈ T, (((v i * ψ (i*d)).re : ℝ) : ℂ)) = 0 := by
    simp_rw [hpoint]
    rw [sum_comm]
    apply sum_eq_zero
    intro S hS
    rw [← mul_sum]
    have hz := sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (hzero S hS))
    change (∑ d : ZMod N, ψ (((∑ i ∈ S, i) - ∑ i ∈ T \ S, i) * d)) = 0 at hz
    rw [hz, mul_zero]
  exact_mod_cast he

end PSCC

namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

/-- Chang's bound for the actual cyclic characters, with phases from
    the large coefficients. -/
theorem zmod_dissociated_spectrum_bound {N : ℕ} [NeZero N]
    (L U : Finset (ZMod N)) (hU : U.Nonempty) (hL : AddDissociated (L : Set (ZMod N)))
    (v : ZMod N → ℂ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (phase : ∀ i ∈ L, ‖v i‖ ≤ 1)
    (large : ∀ i ∈ L, t*(U.card:ℝ) ≤ ∑ d ∈ U, (v i*ZMod.stdAddChar (i*d)).re) :
    (L.card:ℝ)*t^2/4 ≤ Real.log ((Fintype.card (ZMod N):ℝ)/U.card) := by
  classical
  have H := spectral_dissociated_card_bound L univ U
    (fun i d => (v i*ZMod.stdAddChar (i*d)).re)
    hU (subset_univ _) t ht ht1
  apply H
  · intro i hi d _
    calc
      _ ≤ ‖v i*ZMod.stdAddChar (i*d)‖ := Complex.abs_re_le_norm _
      _ = ‖v i‖ := by rw [norm_mul]; simp [ZMod.stdAddChar]
      _ ≤ _ := phase i hi
  · exact large
  · intro T hT hn
    have hLT : AddDissociated (T : Set (ZMod N)) :=
      fun J hJ K hK eq => hL (hJ.trans hT) (hK.trans hT) eq
    have H := zmod_dissociated_character_moment T hn hLT (fun i => (t/2:ℝ)*v i)
    simpa only [mul_assoc,Complex.re_ofReal_mul] using H

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

/-- Extract a phase turning a complex coefficient into its positive modulus. -/
theorem phase_large_coefficient (z : ℂ) :
    ∃ v : ℂ, ‖v‖ ≤ 1 ∧ (v*z).re = ‖z‖ := by
  by_cases hz : z=0
  · subst z
    exact ⟨0,by simp,by simp⟩
  let v := conj z / (‖z‖:ℂ)
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnC : (‖z‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  refine ⟨v,?_,?_⟩
  · unfold v
    rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,
      div_self hn.ne']
  · have eq : v*z = (‖z‖:ℂ) := by
      unfold v
      rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj, ← Complex.sq_norm,
        Complex.ofReal_pow]
      field_simp; ring
    rw [eq,Complex.ofReal_re]

/-- The actual finite Chang large spectrum of a subset of a cyclic group
    is signed-spanned by a dissociated set of the stated size. -/
theorem zmod_large_spectrum_span {N : ℕ} [NeZero N]
    (U : Finset (ZMod N)) (hU : U.Nonempty) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let F := (univ : Finset (ZMod N)).filter
      (fun i => t*(U.card:ℝ) ≤ ‖∑ d ∈ U, ZMod.stdAddChar (i*d)‖)
    ∃ L ⊆ F, AddDissociated (L : Set (ZMod N)) ∧
      (L.card:ℝ)*t^2/4 ≤ Real.log ((Fintype.card (ZMod N):ℝ)/U.card) ∧
      ∀ x ∈ F, ∃ T V : Finset (ZMod N), T ⊆ L ∧ V ⊆ L ∧ Disjoint T V ∧
        x = (∑ y ∈ T, y) - ∑ y ∈ V, y := by
  classical
  intro F
  obtain ⟨L,sub,hL,span⟩ := dissociated_signed_span F
  choose v phase vmean using fun i : ZMod N => phase_large_coefficient
    (∑ d ∈ U, (ZMod.stdAddChar (i*d) : ℂ))
  refine ⟨L,sub,hL,zmod_dissociated_spectrum_bound L U hU hL v t ht ht1
    (fun i _ => phase i) ?_,span⟩
  intro i hi
  have lower := (mem_filter.mp (sub hi)).2
  calc
    _ ≤ ‖∑ d ∈ U, (ZMod.stdAddChar (i*d) : ℂ)‖ := lower
    _ = (v i*(∑ d ∈ U, (ZMod.stdAddChar (i*d) : ℂ))).re := (vmean i).symm
    _ = _ := by
      rw [mul_sum]
      exact map_sum Complex.reCLM _ _

end PSCC
