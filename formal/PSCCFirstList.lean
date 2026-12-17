import PSCCMerge

namespace PSCC
open Finset
open scoped Pointwise

theorem mem_levelCentres_exists_treeCentre (u : ℕ → ℤ) (x : ℤ)
    (D j : ℕ) {y : ℤ} (hy : y ∈ levelCentres u x D j) :
    ∃ bits : ℕ → Bool, y = treeCentre u bits x D j := by
  classical
  obtain ⟨f,_,rfl⟩ := mem_image.mp hy
  let bits (h : ℕ) := if hh : h ∈ Ico j D then f ⟨h,hh⟩ else false
  refine ⟨bits, ?_⟩
  unfold treeCentre
  congr 1
  rw [← Finset.sum_coe_sort (Ico j D) (fun h => if bits h then u h else 0)]
  exact sum_congr rfl fun h _ => by rw [show bits h = f h by exact dif_pos h.property]

noncomputable def blockFirstList (u : ℕ → ℤ) (T : ℕ → Family)
    (root : Option ℤ) (D : ℕ) : Family :=
  match root with
  | none => ∅
  | some x => (range (D+1)).biUnion fun j => levelCentres u x D j + T j

/-- All subsets of high bits occur once per level; no extra factor for the
    low bits of a block is paid in the first list. -/
theorem blockFirstList_card (u : ℕ → ℤ) (T : ℕ → Family) (root : Option ℤ) (D : ℕ) :
    (blockFirstList u T root D).card ≤ ∑ j ∈ range (D+1), 2^(D-j)*(T j).card := by
  classical
  rcases root with _ | x
  · simp [blockFirstList]
  · unfold blockFirstList
    refine card_biUnion_le.trans (sum_le_sum fun j _ => ?_)
    exact card_add_le.trans (Nat.mul_le_mul_right _ (levelCentres_card _ _ _ _))

theorem blockFirstList_subset (u : ℕ → ℤ) (T X X' : ℕ → Family)
    (root : Option ℤ) (D : ℕ) (C : Family)
    (rootGood : ∀ x, root = some x → x ∈ X D)
    (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (arrive : ∀ j < D, X' j + T j ⊆ C)
    (top : X D + T D ⊆ C) : blockFirstList u T root D ⊆ C := by
  classical
  rcases root with _ | x
  · exact empty_subset _
  · intro y hy
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp hy
    obtain ⟨a,ha,t,ht,rfl⟩ := mem_add.mp h
    obtain ⟨bits,rfl⟩ := mem_levelCentres_exists_treeCentre u x D j ha
    have le : j ≤ D := by have := mem_range.mp hj; omega
    by_cases hjD : j < D
    · exact arrive j hjD (mem_add.mpr ⟨_,treeCentre_mem_pruned X X' u bits x D j hjD
        (rootGood x rfl) sub link,t,ht,rfl⟩)
    · have eq : j = D := by omega
      subst j
      exact top (mem_add.mpr ⟨_,treeCentre_mem X X' u bits x D (rootGood x rfl) sub link
        D le_rfl,t,ht,rfl⟩)

/-- The actual first list contains the summands of all selected root paths. -/
theorem firstList_path_mem {ι : Type*} (blocks : Finset ι) (root : ι → Option ℤ)
    (u : ℕ → ℤ) (T : ℕ → Family) (D j : ℕ) (bits : ℕ → Bool)
    {b : ι} (hb : b ∈ blocks) {x : ℤ} (hx : root b = some x)
    (hj : j ≤ D) {t : ℤ} (ht : t ∈ T j) :
    treeCentre u bits x D j+t ∈ blocks.biUnion (fun b => blockFirstList u T (root b) D) := by
  classical
  refine mem_biUnion.mpr ⟨b,hb,?_⟩
  rw [hx,blockFirstList]
  exact mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),
    mem_add.mpr ⟨_,treeCentre_mem_levelCentres u bits x D j,t,ht,rfl⟩⟩

theorem firstList_card {ι : Type*} (blocks : Finset ι) (root : ι → Option ℤ)
    (u : ℕ → ℤ) (T : ℕ → Family) (D : ℕ) :
    (blocks.biUnion (fun b => blockFirstList u T (root b) D)).card ≤
    blocks.card * (∑ j ∈ range (D+1), 2^(D-j)*(T j).card) := by
  classical
  exact card_biUnion_le.trans ((sum_le_sum fun b _ => blockFirstList_card u T (root b) D).trans_eq
    (by simp))

end PSCC
