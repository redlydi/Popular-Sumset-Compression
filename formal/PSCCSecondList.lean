import PSCCWindows
import PSCCRepair

namespace PSCC
open Finset MeasureTheory

noncomputable def pickPartners (A Y T : Family) : Family :=
  Classical.choose (choose_partners A Y T)

theorem pickPartners_spec (A Y T : Family) :
    pickPartners A Y T ⊆ A ∧ (pickPartners A Y T).card ≤ Y.card ∧
      ∀ y ∈ Y, supplied A (pickPartners A Y T) T y :=
  Classical.choose_spec (choose_partners A Y T)

noncomputable def sharedPartnerList {G : Type*} [Add G]
    (ψ : ℤ → G) (bias : G) (A : Family) (Y T : ℕ → Family) (V : ℕ → Set G) (D : ℕ) : Family :=
  (range (D+1)).biUnion fun j => pickPartners A (windowedDifferences ψ bias (Y j) (V j)) (T j)

theorem concrete_shared_window_cover {G : Type*} [AddCommGroup G]
    (ψ : ℤ →+ G) (bias : G) (A B₀ S : Family) (Y E T : ℕ → Family)
    (u : ℕ → ℤ) (V : ℕ → Set G) (D : ℕ) (x : ℤ → ℕ → ℤ)
    (first : ∀ s ∈ S, ∀ j ≤ D, ∀ t ∈ T j, x s j+t ∈ B₀)
    (yfirst : ∀ s ∈ S, s-x s 0 ∈ Y 0)
    (vfirst : ∀ s ∈ S, ψ (s-x s 0)+bias ∈ V 0)
    (advance : ∀ j < D, nextWindow (V j) (ψ (u j)) ⊆ V (j+1))
    (step : ∀ s ∈ S, ∀ j < D, x s j = x s (j+1) ∨ x s j = x s (j+1)+u j)
    (bad : ∀ s ∈ S, ∀ j < D, fails A (T j) (s-x s j) → s-x s j ∈ E j)
    (lift : ∀ j < D, next (E j) (u j) ⊆ Y (j+1))
    (top : ∀ s ∈ S, ¬fails A (T D) (s-x s D)) :
    let B₁ := sharedPartnerList ψ bias A Y T V D
    B₁ ⊆ A ∧ B₁.card ≤ ∑ j ∈ range (D+1), (windowedDifferences ψ bias (Y j) (V j)).card ∧
      ∀ s ∈ S, ∃ a ∈ B₀, ∃ b ∈ B₁, a+b=s := by
  classical
  intro B₁
  let Yw (j : ℕ) := windowedDifferences ψ bias (Y j) (V j)
  let C (j : ℕ) := pickPartners A (Yw j) (T j)
  have sub : B₁ ⊆ A := by
    intro b hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact (pickPartners_spec A (Yw j) (T j)).1 hj
  have card : B₁.card ≤ ∑ j ∈ range (D+1), (Yw j).card :=
    card_biUnion_le.trans
      (sum_le_sum fun j _ => (pickPartners_spec A (Yw j) (T j)).2.1)
  have supply (j : ℕ) (y : ℤ) := (pickPartners_spec A (Yw j) (T j)).2.2 y
  refine ⟨sub,card,?_⟩
  intro s hs
  have windows := shifted_g_membership ψ bias V u s (x s) D
    (vfirst s hs) advance (step s hs)
  by_contra! no
  have fail (j : ℕ) (hj : j ≤ D) (hy : s-x s j ∈ Y j) : fails A (T j) (s-x s j) := by
    have yw : s-x s j ∈ Yw j := by
      unfold Yw windowedDifferences
      exact mem_filter.mpr ⟨hy,windows j hj⟩
    rcases supply j _ yw with h | ⟨t,ht,ht'⟩
    · exact h
    · have hm : s-x s j-t ∈ B₁ := mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),ht'⟩
      exact False.elim (no (x s j+t) (first s hs j hj t ht) (s-x s j-t) hm (by omega))
  have inY (j : ℕ) (hj : j ≤ D) : s-x s j ∈ Y j := by
    induction j with
    | zero => exact yfirst s hs
    | succ j ih =>
      have hj' : j < D := by omega
      have hb := bad s hs j hj' (fail j hj'.le (ih hj'.le))
      apply lift j hj'
      rcases step s hs j hj' with h | h
      · exact mem_union_left _ (by simpa only [h] using hb)
      · exact mem_union_right _ (mem_image.mpr ⟨_,hb,by omega⟩)
  exact top s hs (fail D le_rfl (inY D le_rfl))

/-- Picking one output for each finite list does not introduce a
    measurability assumption into the torus draw. -/
theorem finite_filter_measurable {Ω : Type*} [MeasurableSpace Ω]
    (Y : Family) (P : Ω → ℤ → Prop) [∀ z x, Decidable (P z x)]
    (hp : ∀ x ∈ Y, MeasurableSet {z | P z x}) :
    letI : MeasurableSpace Family := ⊤
    Measurable (fun z => Y.filter (P z)) := by
  classical
  letI : MeasurableSpace Family := ⊤
  apply measurable_to_countable'
  intro U
  by_cases sub : U ⊆ Y
  · have eq : {z : Ω | Y.filter (P z) = U} = ⋂ x ∈ Y, {z : Ω | P z x ↔ x ∈ U} := by
      ext z
      simp only [Set.mem_setOf_eq,Set.mem_iInter]
      constructor
      · intro hh x hx
        rw [← hh]
        simp [hx]
      · intro hh
        ext x
        by_cases hx : x ∈ Y
        · simpa only [mem_filter,hx,true_and] using hh x hx
        · have nh : x ∉ U := fun hxU => hx (sub hxU)
          simp [hx,nh]
    change MeasurableSet {z : Ω | Y.filter (P z) = U}
    rw [eq]
    exact MeasurableSet.biInter Y.countable_toSet (fun x hx => by
      by_cases h : x ∈ U
      · simpa [h] using hp x hx
      · convert (hp x hx).compl using 1
        ext z
        simp only [Set.mem_setOf_eq, Set.mem_compl_iff,h,iff_false])
  · have eq : {z : Ω | Y.filter (P z) = U} = ∅ := by
      apply Set.eq_empty_iff_forall_not_mem.mpr
      intro z hz
      exact sub (hz ▸ filter_subset (P z) Y)
    change MeasurableSet {z : Ω | Y.filter (P z) = U}
    rw [eq]
    exact MeasurableSet.empty

end PSCC
