import PSCCTreeRootLaw
import PSCCActualRun

namespace PSCC
open Finset
open scoped Pointwise
attribute [local instance] Classical.propDecidable

noncomputable def patternEntries {k : ℕ} {D : Family} (T : Fin k → ↥D) : Family :=
  univ.image (fun i => (T i).val)

theorem patternEntries_card {k : ℕ} {D : Family} (T : Fin k → ↥D) :
    (patternEntries T).card ≤ k :=
  card_image_le.trans_eq (by simp)

theorem fibre_patternEntries_subset (C X D : Family) {k : ℕ} (T : Fin k → ↥D) :
    fibre C X D T + patternEntries T ⊆ C := by
  intro x hx
  obtain ⟨z,hz,t,ht,rfl⟩ := mem_add.mp hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp ht
  exact (mem_filter.mp hz).2 i

theorem root_pattern_bad_card (C A X D : Family) (s : ℤ)
    {k : ℕ} (T : Fin k → ↥D) :
    (((fibre C X D T).filter (fun x => fails A (patternEntries T) (s-x))).card:ℝ) =
      cost C A X D {s} T := by
  classical
  have eq (z : ℤ) : fails A (patternEntries T) (s-z) ↔ ∀ i, s-z-(T i).val ∉ A := by
    constructor
    · intro h i
      exact h _ (mem_image_of_mem _ (mem_univ i))
    · intro h t ht
      obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      exact h i
  unfold cost
  rw [sum_singleton]
  simp_rw [← eq]
  calc
    _ = ∑ x ∈ fibre C X D T, if fails A (patternEntries T) (s-x) then (1:ℝ) else 0 := by
      rw [sum_boole]
    _ = _ := (Finset.sum_coe_sort (fibre C X D T)
      (fun x => if fails A (patternEntries T) (s-x) then (1:ℝ) else 0)).symm

/-- At the final level replace the previous root pool by the actual
    conditional fibre. The interior centres and failure sets are unchanged. -/
theorem insert_conditioned_root (X X' T : ℕ → Family) (D : ℕ) (u : ℕ → ℤ)
    (Q C F Troot : Family) (D0 : 0 < D)
    (initial : X 0 ⊆ Q)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (sub : ∀ j < D, X' j ⊆ X j)
    (arrive : ∀ j < D, X' j+T j ⊆ C)
    (rootSub : F ⊆ X D) (top : F+Troot ⊆ C) :
    let Y := Function.update X D F
    let V := Function.update T D Troot
    Y 0 ⊆ Q ∧ (∀ j < D, X' j ⊆ Y j) ∧
      (∀ j < D, Y (j+1) ⊆ merged (X' j) (u j)) ∧
      (∀ j < D, X' j+V j ⊆ C) ∧ Y D+V D ⊆ C := by
  classical
  intro Y V
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Y,ne_of_lt D0] using initial
  · intro j hj
    simpa [Y,ne_of_lt hj] using sub j hj
  · intro j hj
    by_cases h : j+1=D
    · have hh := rootSub.trans (h ▸ link j hj)
      simpa [Y,h] using hh
    · simpa [Y,h] using link j hj
  · intro j hj
    simpa [V,ne_of_lt hj] using arrive j hj
  · simpa [Y,V] using top

end PSCC
