import PSCC
import Mathlib.Algebra.BigOperators.Intervals

namespace PSCC
open Finset

/-- Partner sets having their second summand in the actual residual. -/
def residualPartners (A R : Family) (s : ℤ) := A.filter fun x => s-x ∈ R

/-- A common first summand injects into a difference representation in the
    residual, with orientation s-t. -/
theorem residual_partner_intersection (A R : Family) (s t : ℤ) :
    ((residualPartners A R s) ∩ (residualPartners A R t)).card ≤
      (R.filter fun a => a-(s-t) ∈ R).card := by
  refine card_le_card_of_injOn (fun x => s-x) ?_ ?_
  · intro x hx
    obtain ⟨hs,ht⟩ := mem_inter.mp hx
    have Hs := (mem_filter.mp hs).2
    have Ht := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨Hs,?_⟩
    rwa [show s-x-(s-t)=t-x by omega]
  · intro x _ y _ h
    dsimp at h
    omega

/-- Counting squared overlaps bounds the number of differences surviving
    a large-overlap threshold. -/
theorem energy_large_difference_bound (D : Family) (r : ℤ → ℝ) (threshold cap : ℝ)
    (ht : 0 < threshold) (hcap : (∑ d ∈ D, r d ^ 2) ≤ cap) :
    (((D.filter fun d => threshold ≤ r d).card):ℝ) ≤ cap/threshold^2 := by
  classical
  let E := D.filter (fun d => threshold ≤ r d)
  apply (le_div_iff₀ (pow_pos ht 2)).mpr
  change (E.card:ℝ)*threshold^2 ≤ cap
  calc
    _ = ∑ _d ∈ E, threshold^2 := by simp
    _ ≤ ∑ d ∈ E, r d^2 := by
      exact sum_le_sum fun d hd => pow_le_pow_left₀ ht.le (mem_filter.mp hd).2 2
    _ ≤ ∑ d ∈ D, r d^2 := sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun d _ _ => sq_nonneg _)
    _ ≤ _ := hcap

/-- Each common partner yields a distinct usable anchor for the row and
    its difference. -/
theorem usable_anchor_intersection (A C D : Family) (s v : ℤ)
    (hc : ∀ x ∈ C, s-x ∈ A) (hd : ∀ x ∈ D, x ∈ A ∧ v-x ∈ A) :
    (C ∩ D).card ≤ (A.filter fun a => v-a ∈ A ∧ s-v+a ∈ A).card := by
  refine card_le_card_of_injOn (fun x => v-x) ?_ ?_
  · intro x hx
    obtain ⟨hxC,hxD⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨(hd x hxD).2,?_⟩
    exact ⟨by rw [sub_sub_cancel]; exact (hd x hxD).1,by rw [show s-v+(v-x)=s-x by omega]; exact hc x hxC⟩
  · intro x _ y _ h
    dsimp at h
    omega

end PSCC
namespace PSCC
open Finset

/-- Average common-partner size in the sparse repair argument, before
    any degree or sampling estimates. -/
theorem common_partner_second_moment (A F : Family) (C : ℤ → Family) (rho : ℝ)
    (hA : A.Nonempty) (rho0 : 0 ≤ rho)
    (inside : ∀ s ∈ F, C s ⊆ A)
    (large : ∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card) :
    rho^2*(A.card:ℝ)*(F.card:ℝ)^2 ≤
      ∑ s ∈ F, ∑ t ∈ F, (((C s)∩(C t)).card : ℝ) := by
  classical
  let hit (x s : ℤ) := if x ∈ C s then (1:ℝ) else 0
  let H (x : ℤ) := ∑ s ∈ F, hit x s
  have one (s : ℤ) (hs : s ∈ F) : (∑ x ∈ A, hit x s) = (C s).card := by
    unfold hit
    rw [sum_boole]
    have eq : (A.filter fun x => x ∈ C s) = C s := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside s hs h,h⟩⟩
    rw [eq]
  have pair (s : ℤ) (hs : s ∈ F) (t : ℤ) :
      (((C s)∩(C t)).card : ℝ) = ∑ x ∈ A, hit x s*hit x t := by
    have eq : (C s)∩(C t) = A.filter fun x => x ∈ C s ∧ x ∈ C t := by
      ext x
      exact ⟨fun h => mem_filter.mpr ⟨inside s hs (mem_inter.mp h).1,mem_inter.mp h⟩,
        fun h => mem_inter.mpr (mem_filter.mp h).2⟩
    rw [eq,← sum_boole]
    apply sum_congr rfl
    intro x _
    by_cases h : x ∈ C s <;> by_cases ht : x ∈ C t <;> simp [hit,h,ht]
  have first : rho*(A.card:ℝ)*(F.card:ℝ) ≤ ∑ x ∈ A, H x := by
    unfold H
    rw [sum_comm]
    calc
      _ = ∑ _s ∈ F, rho*(A.card:ℝ) := by simp [mul_comm]
      _ ≤ ∑ s ∈ F, ∑ x ∈ A, hit x s := by
        exact sum_le_sum fun s hs => (large s hs).trans_eq (one s hs).symm
  have second : (∑ s ∈ F, ∑ t ∈ F, (((C s)∩(C t)).card : ℝ)) =
      ∑ x ∈ A, (H x)^2 := by
    calc
      _ = ∑ s ∈ F, ∑ t ∈ F, ∑ x ∈ A, hit x s*hit x t := by
        exact sum_congr rfl fun s hs => sum_congr rfl fun t _ => pair s hs t
      _ = ∑ s ∈ F, ∑ x ∈ A, ∑ t ∈ F, hit x s*hit x t := by
        exact sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x ∈ A, ∑ s ∈ F, ∑ t ∈ F, hit x s*hit x t := sum_comm
      _ = _ := by
        unfold H
        simp_rw [pow_two,sum_mul,mul_sum]
  have Ach : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
  have lower2 := pow_le_pow_left₀ (show 0 ≤ rho*(A.card:ℝ)*(F.card:ℝ) by positivity) first 2
  have cauchy : (∑ x ∈ A, H x)^2 ≤ (A.card:ℝ)*(∑ x ∈ A, (H x)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) H
  rw [second]
  apply le_of_mul_le_mul_left _ Ach
  calc
    _ = (rho*(A.card:ℝ)*(F.card:ℝ))^2 := by ring
    _ ≤ _ := lower2.trans cauchy

end PSCC
namespace PSCC
open Finset

/-- A bounded row sum can be large only if many entries exceed the threshold. -/
theorem sum_le_threshold_add_high {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    (t cap : ℝ) (ht : 0 ≤ t) (hcap : ∀ i ∈ F, f i ≤ cap) :
    (∑ i ∈ F, f i) ≤ (F.card:ℝ)*t +
      cap*((F.filter fun i => t ≤ f i).card:ℝ) := by
  classical
  calc
    _ ≤ ∑ i ∈ F, (t+cap*(if t ≤ f i then (1:ℝ) else 0)) := by
      apply sum_le_sum
      intro i hi
      by_cases h : t ≤ f i
      · simp only [if_pos h,mul_one]
        exact (hcap i hi).trans (le_add_of_nonneg_left ht)
      · simp only [if_neg h,mul_zero,add_zero]
        exact (lt_of_not_ge h).le
    _ = _ := by rw [sum_add_distrib,← mul_sum,sum_boole,sum_const,nsmul_eq_mul]

/-- At least a ρ²/4 fraction of any remaining family has at least that
    fraction of good neighbors. This is the deterministic input to the
    sparse sampling repair. -/
theorem sparse_repair_dense_rows (A F : Family) (C : ℤ → Family) (rho : ℝ)
    (hA : A.Nonempty) (hF : F.Nonempty) (rho0 : 0 ≤ rho)
    (inside : ∀ s ∈ F, C s ⊆ A)
    (large : ∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card) :
    let degree (s : ℤ) := (F.filter fun t =>
      rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C t)).card:ℝ)).card
    rho^2/4*(F.card:ℝ) ≤ ((F.filter fun s => rho^2/4*(F.card:ℝ) ≤ (degree s:ℝ)).card:ℝ) := by
  classical
  intro degree
  let n : ℝ := A.card
  let m : ℝ := F.card
  have n0 : 0 < n := by unfold n; exact_mod_cast card_pos.mpr hA
  have m0 : 0 < m := by unfold m; exact_mod_cast card_pos.mpr hF
  have row (s : ℤ) (hs : s ∈ F) :
      (∑ t ∈ F, (((C s)∩(C t)).card:ℝ)) ≤
        m*(rho^2*n/2) + n*(degree s:ℝ) := by
    refine sum_le_threshold_add_high F _ _ _ (by positivity) ?_
    intro t _
    exact Nat.cast_le.mpr (card_le_card (inter_subset_left.trans (inside s hs)))
  have moment := common_partner_second_moment A F C rho hA rho0 inside large
  have rows := sum_le_sum row
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at rows
  have degrees : rho^2/2*m^2 ≤ ∑ s ∈ F, (degree s:ℝ) := by
    apply le_of_mul_le_mul_left _ n0
    change rho^2*n*m^2 ≤ _ at moment
    change _ ≤ m*(m*(rho^2*n/2))+n*(∑ s ∈ F, (degree s:ℝ)) at rows
    nlinarith only [moment,rows]
  have sumD := sum_le_threshold_add_high F (fun s => (degree s:ℝ)) (rho^2/4*m) m
    (by positivity) (fun s _ => Nat.cast_le.mpr (card_filter_le _ _))
  change rho^2/4*m ≤ _
  apply le_of_mul_le_mul_left _ m0
  nlinarith only [degrees,sumD]

end PSCC
