import PSCC
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import PSCCMerge
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace PSCC
open Finset

/-- Finite product mass of vectors having a tail coordinate is bounded by the
sum of the marginal tail masses. A restriction to resonant vectors can only
decrease the left side. -/
theorem fourier_tail_union {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → α → ℝ) (tail : ι → Finset α)
    (hw : ∀ i a, 0 ≤ w i a) (hn : ∀ i, ∑ a, w i a = 1)
    (S : Finset (ι → α)) (hS : ∀ x ∈ S, ∃ i, x i ∈ tail i) :
    (∑ x ∈ S, ∏ i, w i (x i)) ≤ ∑ i, ∑ a ∈ tail i, w i a := by
  classical
  let v (i j : ι) (a : α) : ℝ :=
    if j = i ∧ a ∉ tail i then 0 else w j a
  have hv (i j : ι) (a : α) : 0 ≤ v i j a := by
    unfold v
    split
    · exact le_rfl
    · exact hw _ _
  have hx (x : ι → α) (hxS : x ∈ S) :
      (∏ j, w j (x j)) ≤ ∑ i, ∏ j, v i j (x j) := by
    obtain ⟨i, hi⟩ := hS x hxS
    have eq : (∏ j, v i j (x j)) = ∏ j, w j (x j) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [v, hi]
      · simp [v, hj]
    rw [← eq]
    exact single_le_sum (f := fun j => ∏ k, v j k (x k)) (fun j _ => prod_nonneg fun k _ => hv j k _) (mem_univ i)
  have hc (i : ι) : (∑ x : ι → α, ∏ j, v i j (x j)) =
      ∑ a ∈ tail i, w i a := by
    rw [← Fintype.prod_sum, prod_eq_single i]
    · simp [v, ← sum_filter]
    · intro j _ hj
      simpa [v, hj] using hn j
    · simp
  calc
    _ ≤ ∑ x ∈ S, ∑ i, ∏ j, v i j (x j) := sum_le_sum hx
    _ ≤ ∑ x : ι → α, ∑ i, ∏ j, v i j (x j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        sum_nonneg fun i _ => prod_nonneg fun j _ => hv i j _
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => hc i

end PSCC
namespace PSCC
open Finset

/-- Finite resonant contribution in the alignment integral: phase factors
    do not change the estimate, since we only use their norm bound.
    The zero vector contributes the separately supplied value c₀. -/
theorem finite_resonant_lower {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → α → ℝ) (tail : ι → Finset α)
    (hw : ∀ i a, 0 ≤ w i a) (hn : ∀ i, ∑ a, w i a = 1)
    (S : Finset (ι → α)) (hS : ∀ x ∈ S, ∃ i, x i ∈ tail i)
    (term : (ι → α) → ℝ) (c₀ err : ℝ)
    (hterm : ∀ x ∈ S, |term x| ≤ ∏ i, w i (x i))
    (herr : (∑ i, ∑ a ∈ tail i, w i a) ≤ err) :
    c₀ - err ≤ c₀ + ∑ x ∈ S, term x := by
  have mass := (fourier_tail_union w tail hw hn S hS).trans herr
  have hnorm : (∑ x ∈ S, |term x|) ≤ err := (sum_le_sum hterm).trans mass
  have negsum : -(∑ x ∈ S, |term x|) ≤ ∑ x ∈ S, term x := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun x _ => neg_abs_le _
  linarith only [hnorm, negsum]

/-- Short independence forces a nonzero resonant vector outside the box
    with integer coefficients from -R through R. -/
theorem resonant_has_large_coefficient {j : ℕ} (R : ℤ)
    (u a : Fin j → ℤ) (indep : shortIndependent R u)
    (resonant : (∑ i, a i*u i) = 0)
    (nonzero : ∃ i, a i ≠ 0) : ∃ i, R < |a i| := by
  classical
  by_contra! h
  obtain ⟨i, hi⟩ := nonzero
  exact hi (indep a (fun k => abs_le.mp (h k)) resonant i)

end PSCC

namespace PSCC
open Finset

private theorem invsq_succ_le_sub (x : ℝ) (hx : 0 < x) :
    1 / (x + 1)^2 ≤ 1 / x - 1 / (x + 1) := by
  have hx1 : 0 < x + 1 := by linarith
  calc
    _ ≤ 1 / (x * (x + 1)) := by
      apply div_le_div_of_nonneg_left zero_le_one (mul_pos hx hx1)
      nlinarith
    _ = _ := by
      field_simp [hx.ne', hx1.ne']

theorem inverse_square_Ico_tail (R T : ℕ) (hR : 0 < R) :
    (∑ m ∈ Ico (R + 1) T, (1 : ℝ) / (m : ℝ)^2) ≤ 1 / (R : ℝ) := by
  have strong (k : ℕ) :
      (∑ m ∈ Ico (R + 1) (R + 1 + k), (1 : ℝ) / (m : ℝ)^2)
        ≤ 1 / (R : ℝ) - 1 / ((R + k : ℕ) : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show R + 1 + (k + 1) = (R + 1 + k) + 1 by omega,
        sum_Ico_succ_top (show R + 1 ≤ R + 1 + k by omega)]
      have hs := invsq_succ_le_sub ((R + k : ℕ) : ℝ)
        (by exact_mod_cast (show 0 < R + k by omega))
      have he : ((R + 1 + k : ℕ) : ℝ) = ((R + k : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show R + 1 + k = R + k + 1 by omega)
      rw [he]
      push_cast at ih hs ⊢
      simp only [← add_assoc] at hs ⊢
      linarith only [ih, hs]
  by_cases hT : R + 1 ≤ T
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
    exact (strong k).trans (sub_le_self _ (by positivity))
  · rw [show Ico (R + 1) T = ∅ from Ico_eq_empty_of_le (by omega), sum_empty]
    positivity

end PSCC

namespace PSCC
open Finset

/-- Two-sided finite Fourier tail: each positive absolute value has at
    most two signs. This applies to every finite truncation of the kernel. -/
theorem signed_fourier_tail_bound (R T : ℕ) (hR : 0 < R) (q : ℝ)
    (hq : 0 < q) (S : Finset ℤ) (c : ℤ → ℝ)
    (rangeS : ∀ a ∈ S, R < a.natAbs ∧ a.natAbs < T)
    (bound : ∀ a ∈ S, c a ≤ (1/q)/((a.natAbs:ℝ)^2)) :
    (∑ a ∈ S, c a) ≤ 2/(q*(R:ℝ)) := by
  classical
  let V := Ico (R+1) T
  have maps : ∀ a ∈ S, a.natAbs ∈ V := by
    intro a ha
    obtain ⟨hl,hu⟩ := rangeS a ha
    exact mem_Ico.mpr ⟨hl,hu⟩
  have fib (k : ℕ) : (S.filter fun a => a.natAbs = k).card ≤ 2 := by
    have sub : (S.filter fun a => a.natAbs = k) ⊆ {(k:ℤ), -(k:ℤ)} := by
      intro a ha
      have ha' := (mem_filter.mp ha).2
      have h := Int.natAbs_eq a
      rw [ha'] at h
      simpa only [mem_insert, mem_singleton] using h
    exact (card_le_card sub).trans card_le_two
  calc
    _ = ∑ k ∈ V, ∑ a ∈ S.filter (fun a => a.natAbs = k), c a :=
      (sum_fiberwise_of_maps_to maps c).symm
    _ ≤ ∑ k ∈ V, 2*((1/q)/((k:ℝ)^2)) := by
      apply sum_le_sum
      intro k _
      calc
        _ ≤ ∑ _a ∈ S.filter (fun a => a.natAbs = k), (1/q)/((k:ℝ)^2) := by
          apply sum_le_sum
          intro a ha
          obtain ⟨hs,he⟩ := mem_filter.mp ha
          simpa only [he] using bound a hs
        _ = ((S.filter fun a => a.natAbs = k).card : ℝ)*((1/q)/((k:ℝ)^2)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fib k) (by positivity)
    _ = (2/q)*∑ k ∈ V, (1:ℝ)/(k:ℝ)^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ring
    _ ≤ (2/q)*(1/(R:ℝ)) := mul_le_mul_of_nonneg_left (inverse_square_Ico_tail R T hR)
      (by positivity)
    _ = _ := by ring

end PSCC
namespace PSCC
open Finset MeasureTheory

/-- Bounded localized kernels multiply to a lower test function for the
    simultaneous phase event. -/
theorem alignment_product_le_indicator {Ω ι : Type*}
    (J : Finset ι) (target : ι → Set Ω) (g : ι → Ω → ℝ)
    (bounds : ∀ i ∈ J, ∀ x, 0 ≤ g i x ∧ g i x ≤ 1)
    (supported : ∀ i ∈ J, ∀ x ∉ target i, g i x = 0) (x : Ω) :
    (∏ i ∈ J, g i x) ≤ Set.indicator {y | ∀ i ∈ J, y ∈ target i} (fun _ => (1:ℝ)) x := by
  classical
  by_cases hx : x ∈ {y | ∀ i ∈ J, y ∈ target i}
  · rw [Set.indicator_of_mem hx]
    exact prod_le_one (fun i hi => (bounds i hi x).1) (fun i hi => (bounds i hi x).2)
  · rw [Set.indicator_of_not_mem hx]
    have hn : ∃ i ∈ J, x ∉ target i := by
      change ¬ (∀ i ∈ J, x ∈ target i) at hx
      push_neg at hx
      exact hx
    obtain ⟨i, hi, hix⟩ := hn
    rw [prod_eq_zero hi (supported i hi x hix)]

/-- A positive kernel integral certifies the mass of the alignment event. -/
theorem alignment_measure_ge_integral {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (J : Finset ι) (target : ι → Set Ω) (g : ι → Ω → ℝ)
    (meas : MeasurableSet {y | ∀ i ∈ J, y ∈ target i})
    (integr : Integrable (fun x => ∏ i ∈ J, g i x) μ)
    (bounds : ∀ i ∈ J, ∀ x, 0 ≤ g i x ∧ g i x ≤ 1)
    (supported : ∀ i ∈ J, ∀ x ∉ target i, g i x = 0) :
    (∫ x, ∏ i ∈ J, g i x ∂μ) ≤ μ.real {y | ∀ i ∈ J, y ∈ target i} := by
  let S : Set Ω := {y | ∀ i ∈ J, y ∈ target i}
  let f : Ω → ℝ := S.indicator (fun _ => (1:ℝ))
  have fi : Integrable f μ := (integrable_const 1).indicator meas
  have cmp := integral_mono integr fi (alignment_product_le_indicator J target g bounds supported)
  have he : (∫ x, f x ∂μ) = μ.real S := by
    unfold f
    rw [integral_indicator meas, setIntegral_const, smul_eq_mul, mul_one]
  exact cmp.trans_eq he

end PSCC

namespace PSCC
open Finset

/-- Finite product mass of vectors having a tail coordinate is bounded by the
sum of the marginal tail masses. A restriction to resonant vectors can only
decrease the left side. -/
theorem fourier_tail_union_le {ι α : Type*} [Fintype ι] [Fintype α]
    (w : ι → α → ℝ) (tail : ι → Finset α)
    (hw : ∀ i a, 0 ≤ w i a) (hn : ∀ i, ∑ a, w i a ≤ 1)
    (S : Finset (ι → α)) (hS : ∀ x ∈ S, ∃ i, x i ∈ tail i) :
    (∑ x ∈ S, ∏ i, w i (x i)) ≤ ∑ i, ∑ a ∈ tail i, w i a := by
  classical
  let v (i j : ι) (a : α) : ℝ :=
    if j = i ∧ a ∉ tail i then 0 else w j a
  have hv (i j : ι) (a : α) : 0 ≤ v i j a := by
    unfold v
    split
    · exact le_rfl
    · exact hw _ _
  have hx (x : ι → α) (hxS : x ∈ S) :
      (∏ j, w j (x j)) ≤ ∑ i, ∏ j, v i j (x j) := by
    obtain ⟨i, hi⟩ := hS x hxS
    have eq : (∏ j, v i j (x j)) = ∏ j, w j (x j) := by
      apply prod_congr rfl
      intro j _
      by_cases hj : j = i
      · subst j
        simp [v, hi]
      · simp [v, hj]
    rw [← eq]
    exact single_le_sum (f := fun j => ∏ k, v j k (x k)) (fun j _ => prod_nonneg fun k _ => hv j k _) (mem_univ i)
  have hc (i : ι) : (∑ x : ι → α, ∏ j, v i j (x j)) ≤
      ∑ a ∈ tail i, w i a := by
    rw [← Fintype.prod_sum]
    rw [← mul_prod_erase _ _ (mem_univ i)]
    have hi : (∑ a, v i i a) = ∑ a ∈ tail i, w i a := by
      simp [v, ← sum_filter]
    rw [hi]
    have hprod : (∏ j ∈ (univ : Finset ι).erase i, ∑ a, v i j a) ≤ 1 :=
      prod_le_one (fun j _ => sum_nonneg fun a _ => hv i j a) fun j hj => by
        have hji := ne_of_mem_erase hj
        simpa [v,hji] using hn j
    exact mul_le_of_le_one_right (sum_nonneg fun a _ => hw i a) hprod
  calc
    _ ≤ ∑ x ∈ S, ∑ i, ∏ j, v i j (x j) := sum_le_sum hx
    _ ≤ ∑ x : ι → α, ∑ i, ∏ j, v i j (x j) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ =>
        sum_nonneg fun i _ => prod_nonneg fun j _ => hv i j _
    _ ≤ _ := by
      rw [sum_comm]
      exact sum_le_sum fun i _ => hc i

end PSCC
