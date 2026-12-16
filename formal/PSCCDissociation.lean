import PSCC
import Mathlib.Combinatorics.Additive.Dissociation

namespace PSCC
open Finset

/-- A maximal dissociated subset of a finite spectrum signed-spans it. -/
theorem dissociated_signed_span {G : Type*} [AddCommGroup G] (F : Finset G) :
    ∃ L ⊆ F, AddDissociated (L : Set G) ∧
      ∀ x ∈ F, ∃ T U : Finset G, T ⊆ L ∧ U ⊆ L ∧ Disjoint T U ∧
        x = (∑ y ∈ T, y) - ∑ y ∈ U, y := by
  classical
  let P := F.powerset.filter (fun L : Finset G => AddDissociated (L : Set G))
  have hP : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨L, hL, hmax⟩ := P.exists_max_image (fun L => L.card) hP
  obtain ⟨hLF, hLd⟩ := mem_filter.mp hL
  have hLF' := mem_powerset.mp hLF
  refine ⟨L, hLF', hLd, ?_⟩
  intro x hxF
  by_cases hxL : x ∈ L
  · exact ⟨{x}, ∅, singleton_subset_iff.mpr hxL, empty_subset _, by simp, by simp⟩
  have hnot : ¬ AddDissociated (↑(insert x L) : Set G) := by
    intro ht
    have hm : insert x L ∈ P :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxF hLF'), ht⟩
    have hh := hmax _ hm
    rw [card_insert_of_not_mem hxL] at hh
    omega
  obtain ⟨T, U, hT, hU, hD, hne, hsum⟩ :=
    not_addDissociated_iff_exists_disjoint.mp hnot
  have sub (A : Finset G) (hA : (A : Set G) ⊆ ↑(insert x L)) (hxA : x ∉ A) : A ⊆ L := by
    intro z hz
    rcases mem_insert.mp (hA hz) with rfl | hzL
    · exact (hxA hz).elim
    · exact hzL
  have sube (A : Finset G) (hA : (A : Set G) ⊆ ↑(insert x L)) : A.erase x ⊆ L := by
    apply sub _ (fun z hz => hA (mem_erase.mp hz).2)
    simp
  by_cases hxT : x ∈ T
  · have hxU : x ∉ U := fun h => disjoint_left.mp hD hxT h
    refine ⟨U, T.erase x, sub U hU hxU, sube T hT, hD.symm.mono_right (erase_subset _ _), ?_⟩
    have hh := sum_erase_add T (fun y => y) hxT
    exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans (hh.trans hsum))
  · by_cases hxU : x ∈ U
    · refine ⟨T, U.erase x, sub T hT hxT, sube U hU, hD.mono_right (erase_subset _ _), ?_⟩
      have hh := sum_erase_add U (fun y => y) hxU
      exact (eq_sub_iff_add_eq).mpr ((add_comm _ _).trans (hh.trans hsum.symm))
    · exact (hne (hLd (sub T hT hxT) (sub U hU hxU) hsum)).elim

end PSCC

