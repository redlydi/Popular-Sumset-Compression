import PSCCPivotGrowth

namespace PSCC
open Finset
open scoped BigOperators Pointwise

/-- Generate the actual groups, with every pivot assigned to itself. For the
finite growth estimate, hlarge is precisely the surviving-pair condition
after deleting the target pairs with small common difference sets; these sets are built
from the original family F, while pivot selection uses only the survivors W. -/
theorem piece_survivor_groups_with_growth_original (A R F W : Family) (P : Finset Family)
    (hWF : W ⊆ F)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (hRA : R ⊆ A) (hA : A.Nonempty) (δ : ℝ) (hδ : 0 < δ)
    (popular : ∀ s ∈ W, δ*A.card ≤ ((partners A s).card : ℝ))
    (residual : ∀ s ∈ W, ((residualPartners A R s).card : ℝ) ≤ δ*A.card/8)
    (L : Family → Family) (K C h m : ℚ≥0) (hh : 0 < h) (hm : 0 < m)
    (hmin : ∀ I ∈ P, m ≤ (I.card : ℚ≥0)) :
    let active := fun s => activePieces A P s (δ/8)
    let S := fun X => F.filter (fun s => X ∈ active s)
    (∀ s ∈ F, ∀ X ∈ active s,
      X.Nonempty ∧ ((X-X).card : ℚ≥0) ≤ K*X.card ∧ S X ⊆ L X+(X-X) ∧
        ((L X).card : ℚ≥0)^2*(K^5*X.card) ≤ C) →
    (∀ s ∈ W, ∀ X ∈ active s, ∀ Y ∈ active s,
      h ≤ (((S X ∩ S Y) - (S X ∩ S Y)).card : ℚ≥0)) →
    ∃ T ⊆ W, (T.card : ℝ) ≤ 2/δ ∧
      ∃ pivot : ℤ → ℤ, (∀ s ∈ W, pivot s ∈ T) ∧
        ∀ p ∈ T, (pivot p = p) ∧
          let V := W.filter (fun s => pivot s = p)
          let Q := V.biUnion active
          let U := Q.biUnion id
          U ⊆ A ∧ δ*A.card/2 ≤ (U.card : ℝ) ∧
            (∀ s ∈ V, δ*A.card/2 ≤ ((partners U s).card : ℝ)) ∧
            ∃ Z ∈ active p, ((((2:ℕ) • U - (2:ℕ) • U).card : ℚ≥0)) ≤
              (((Q.card : ℚ≥0) * (((C^2/h)^2/m)/Z.card))^4) * (K^8 * Z.card) := by
  classical
  intro active S hK hlarge
  obtain ⟨T,hTW,_,hT,hit⟩ := active_group_pivots A R P W part disj hRA δ hδ hA popular residual
  have actNonempty (s : ℤ) (hs : s ∈ W) : (active s).Nonempty := by
    have hh := active_piece_weight_lower A R P part disj hRA s δ hδ.le (popular s hs) (residual s hs)
    have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hA
    by_contra! h
    change δ*A.card/2 ≤ ∑ X ∈ active s, (X.card : ℝ) at hh
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
    exact (not_le_of_gt (by positivity : 0 < δ*(A.card : ℝ)/2)) hh
  let pivot := fun s : ℤ => if s ∈ T then s else
    if hs : s ∈ W then Classical.choose (hit s hs) else 0
  have hp (s : ℤ) (hs : s ∈ W) : pivot s ∈ T ∧ (active s ∩ active (pivot s)).Nonempty := by
    by_cases h : s ∈ T
    · simpa only [pivot, if_pos h, inter_self] using And.intro h (actNonempty s hs)
    · simpa only [pivot, if_neg h, dif_pos hs] using Classical.choose_spec (hit s hs)
  refine ⟨T,hTW,hT,pivot,(fun s hs => (hp s hs).1),?_⟩
  intro p hpT
  have hpp : pivot p = p := by simp only [pivot,if_pos hpT]
  refine ⟨hpp,?_⟩
  intro V Q U
  have hpW := hTW hpT
  have hpV : p ∈ V := mem_filter.mpr ⟨hpW,hpp⟩
  have hV : V ⊆ W := filter_subset _ _
  have hout : ∀ s ∈ insert p V, s ∈ W := by
    intro s hs
    rcases mem_insert.mp hs with rfl | hs
    · exact hpW
    · exact hV hs
  obtain ⟨hUA,hU,hpop⟩ := active_group_inside_support A R P V part disj hRA δ hδ.le
    ⟨p,hpV⟩ (fun s hs => popular s (hV hs)) (fun s hs => residual s (hV hs))
  obtain ⟨Z,hZ⟩ := actNonempty p hpW
  refine ⟨hUA,hU,hpop,Z,hZ,?_⟩
  apply piece_assigned_group_model_growth V p active S L Z hZ (hK p (hWF hpW) Z hZ).1
    K C h m hh hm
  · intro s hs
    have h := (hp s (hV hs)).2
    rwa [(mem_filter.mp hs).2] at h
  · intro I hI
    exact hmin I (mem_filter.mp hI).1
  · exact fun s hs => hK s (hWF (hout s hs))
  · exact fun s hs => hlarge s (hout s hs)

end PSCC

