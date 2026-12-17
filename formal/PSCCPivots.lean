import PSCC
namespace PSCC
open Finset
open scoped BigOperators

/-- A maximal packing of pairwise disjoint active sets hits every target,
and positive weights charge at most the total budget. -/
theorem weighted_pivot_packing {T I : Type*} [DecidableEq T] [DecidableEq I]
    (targets : Finset T) (indices : Finset I) (active : T → Finset I)
    (w : I → ℝ) (β : ℝ) (hb : 0 < β)
    (hw : ∀ i ∈ indices, 0 ≤ w i)
    (sub : ∀ t ∈ targets, active t ⊆ indices)
    (mass : ∀ t ∈ targets, β ≤ ∑ i ∈ active t, w i) :
    ∃ P ⊆ targets, Set.PairwiseDisjoint (↑P : Set T) active ∧
      (P.card : ℝ) * β ≤ ∑ i ∈ indices, w i ∧
      ∀ t ∈ targets, ∃ p ∈ P, ¬ Disjoint (active t) (active p) := by
  classical
  let choices := targets.powerset.filter (fun P : Finset T => Set.PairwiseDisjoint (↑P : Set T) active)
  have he : (∅ : Finset T) ∈ choices := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (empty_subset _), by simp⟩
  obtain ⟨P,hP,hmax⟩ := exists_max_image choices (fun Q => Q.card) ⟨∅,he⟩
  obtain ⟨hsub,hdis⟩ := mem_filter.mp hP
  have hPt : P ⊆ targets := mem_powerset.mp hsub
  refine ⟨P,hPt,hdis,?_,?_⟩
  · have hbsub : P.biUnion active ⊆ indices := by
      intro i hi
      obtain ⟨t,ht,hi⟩ := mem_biUnion.mp hi
      exact sub t (hPt ht) hi
    calc
      _ = ∑ _t ∈ P, β := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ t ∈ P, ∑ i ∈ active t, w i :=
        sum_le_sum (fun t ht => mass t (hPt ht))
      _ = ∑ i ∈ P.biUnion active, w i := (sum_biUnion hdis).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hbsub (fun i hi _ => hw i hi)
  · intro t ht
    by_contra! hmiss
    have hne : (active t).Nonempty := by
      by_contra! h
      have hh := mass t ht
      rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hh
      exact (not_le_of_gt hb) hh
    have hnot : t ∉ P := by
      intro htP
      have hd := hmiss t htP
      obtain ⟨i, hi⟩ := hne
      exact disjoint_left.mp hd hi hi
    have hnew : insert t P ∈ choices := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset ht hPt), ?_⟩
      rw [coe_insert]
      exact hdis.insert (fun p hp _ => hmiss p hp)
    have hle := hmax (insert t P) hnew
    rw [card_insert_of_not_mem hnot] at hle
    omega

end PSCC
