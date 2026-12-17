import PSCCPieceGrowth
import PSCCActiveGrouping

namespace PSCC
open Finset
open scoped BigOperators Pointwise

/-- The selected common active piece gives the second Ruzsa bridge from
any piece represented in the group to any piece of the pivot. -/
theorem piece_group_cross_to_pivot (V : Family) (p : ℤ)
    (active : ℤ → Finset Family) (B m : ℚ≥0) (hm : 0 < m)
    (hshare : ∀ s ∈ V, (active s ∩ active p).Nonempty)
    (hmin : ∀ I ∈ active p, m ≤ (I.card : ℚ≥0))
    (cross : ∀ s ∈ insert p V, ∀ X ∈ active s, ∀ Y ∈ active s,
      ((X-Y).card : ℚ≥0) ≤ B) :
    ∀ Z ∈ active p, ∀ X ∈ V.biUnion active, ((X-Z).card : ℚ≥0) ≤ B^2/m := by
  intro Z hZ X hX
  obtain ⟨s,hs,hXs⟩ := mem_biUnion.mp hX
  obtain ⟨I,hI⟩ := hshare s hs
  obtain ⟨hIs,hIp⟩ := mem_inter.mp hI
  have hXI := cross s (mem_insert_of_mem hs) X hXs I hIs
  have hIZ := cross p (mem_insert_self _ _) I hIp Z hZ
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ ((X-Z).card : ℚ≥0)*I.card := mul_le_mul_left' (hmin I hIp) _
    _ ≤ B^2 := by rw [pow_two]; exact piece_cross_difference_to_pivot X I Z B B hXI hIZ

/-- Package the first Ruzsa bridge using the common active-target difference pool. -/
theorem piece_shared_pair_cross_bound (X Y S T P Q : Family) (hX : X.Nonempty)
    (hY : Y.Nonempty) (K J C h : ℚ≥0) (hh : 0 < h)
    (kX : ((X-X).card : ℚ≥0) ≤ K * X.card)
    (kY : ((Y-Y).card : ℚ≥0) ≤ J * Y.card)
    (coverX : S ⊆ P+(X-X)) (coverY : T ⊆ Q+(Y-Y))
    (l : h ≤ (((S ∩ T) - (S ∩ T)).card : ℚ≥0))
    (cX : ((P.card : ℚ≥0)^2 * (K^5 * X.card)) ≤ C)
    (cY : ((Q.card : ℚ≥0)^2 * (J^5 * Y.card)) ≤ C) :
    ((X-Y).card : ℚ≥0) ≤ C^2/h := by
  let H := (S ∩ T) - (S ∩ T)
  have hS : H ⊆ S-S := sub_subset_sub inter_subset_left inter_subset_left
  have hT : H ⊆ T-T := sub_subset_sub inter_subset_right inter_subset_right
  have hb := piece_cross_difference_bound X Y S T P Q H hX hY K J kX kY coverX coverY hS hT
  apply (le_div_iff₀ hh).mpr
  calc
    _ ≤ ((X-Y).card : ℚ≥0)*H.card := mul_le_mul_left' l _
    _ ≤ _ := hb
    _ ≤ _ := by simpa only [pow_two] using mul_le_mul' cX cY

/-- Pool the pivot-local translate lists, then bound 2A'−2A' over their union. -/
theorem piece_group_fourfold_growth (pieces : Finset Family) (Z : Family) (hZ : Z.Nonempty)
    (K B : ℚ≥0) (hK : ((Z-Z).card : ℚ≥0) ≤ K*Z.card)
    (cross : ∀ X ∈ pieces, ((X-Z).card : ℚ≥0) ≤ B) :
    let U := pieces.biUnion id
    (((((2:ℕ) • U - (2:ℕ) • U).card : ℚ≥0))) ≤
      (((pieces.card : ℚ≥0) * (B/Z.card))^4) * (K^8 * Z.card) := by
  classical
  intro U
  have hz : (0 : ℚ≥0) < Z.card := by exact_mod_cast card_pos.mpr hZ
  have hE (X : Family) : ∃ P ⊆ X, (P.card : ℚ≥0)*Z.card ≤ ((X-Z).card : ℚ≥0) ∧ X ⊆ P+(Z-Z) := by
    obtain ⟨P,hP,hC,hCover⟩ := piece_ruzsa_translate_cover X Z hZ
    have hc : P.card * Z.card ≤ (X-Z).card := by exact_mod_cast hC
    exact ⟨P,hP,by exact_mod_cast hc,hCover⟩
  let P := fun X => Classical.choose (hE X)
  let W := pieces.biUnion P
  have hW : (W.card : ℚ≥0) ≤ (pieces.card : ℚ≥0)*(B/Z.card) := by
    calc
      _ ≤ ∑ X ∈ pieces, ((P X).card : ℚ≥0) := by
        exact_mod_cast (card_biUnion_le : W.card ≤ ∑ X ∈ pieces, (P X).card)
      _ ≤ ∑ _X ∈ pieces, B/Z.card := by
        apply sum_le_sum
        intro X hX
        exact (le_div_iff₀ hz).mpr (((Classical.choose_spec (hE X)).2.1).trans (cross X hX))
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  have hU : U ⊆ W+(Z-Z) := by
    intro x hx
    obtain ⟨X,hX,hxX⟩ := mem_biUnion.mp hx
    have hx' := ((Classical.choose_spec (hE X)).2.2) hxX
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx'
    exact mem_add.mpr ⟨a,mem_biUnion.mpr ⟨X,hX,ha⟩,b,hb,rfl⟩
  exact (piece_fourfold_model_bound U W Z hZ K hK hU).trans
    (mul_le_mul_right' (pow_le_pow_left' hW 4) _)

theorem piece_assigned_group_model_growth (V : Family) (p : ℤ)
    (active : ℤ → Finset Family) (S L : Family → Family)
    (Z : Family) (hZ : Z ∈ active p) (hZn : Z.Nonempty)
    (K C h m : ℚ≥0) (hh : 0 < h) (hm : 0 < m)
    (hshare : ∀ s ∈ V, (active s ∩ active p).Nonempty)
    (hmin : ∀ I ∈ active p, m ≤ (I.card : ℚ≥0))
    (hK : ∀ s ∈ insert p V, ∀ X ∈ active s,
      X.Nonempty ∧ ((X-X).card : ℚ≥0) ≤ K*X.card ∧ S X ⊆ L X+(X-X) ∧
        ((L X).card : ℚ≥0)^2*(K^5*X.card) ≤ C)
    (hlarge : ∀ s ∈ insert p V, ∀ X ∈ active s, ∀ Y ∈ active s,
      h ≤ (((S X ∩ S Y) - (S X ∩ S Y)).card : ℚ≥0)) :
    let Q := V.biUnion active
    let U := Q.biUnion id
    ((((2:ℕ) • U - (2:ℕ) • U).card : ℚ≥0)) ≤
      (((Q.card : ℚ≥0) * (((C^2/h)^2/m)/Z.card))^4) * (K^8 * Z.card) := by
  intro Q U
  have hc : ∀ s ∈ insert p V, ∀ X ∈ active s, ∀ Y ∈ active s,
      ((X-Y).card : ℚ≥0) ≤ C^2/h := by
    intro s hs X hX Y hY
    obtain ⟨hx,hkx,hcx,hbx⟩ := hK s hs X hX
    obtain ⟨hy,hky,hcy,hby⟩ := hK s hs Y hY
    exact piece_shared_pair_cross_bound X Y (S X) (S Y) (L X) (L Y) hx hy
      K K C h hh hkx hky hcx hcy (hlarge s hs X hX Y hY) hbx hby
  exact piece_group_fourfold_growth Q Z hZn K ((C^2/h)^2/m)
    (hK p (mem_insert_self _ _) Z hZ).2.1
    (piece_group_cross_to_pivot V p active (C^2/h) m hm hshare hmin hc Z hZ)

/-- Generate the actual groups, with every pivot assigned to itself. For the
finite growth estimate, hlarge is precisely the surviving-pair condition
after deleting the target pairs with small common difference sets. -/
theorem piece_survivor_groups_with_growth (A R W : Family) (P : Finset Family)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (hRA : R ⊆ A) (hA : A.Nonempty) (δ : ℝ) (hδ : 0 < δ)
    (popular : ∀ s ∈ W, δ*A.card ≤ ((partners A s).card : ℝ))
    (residual : ∀ s ∈ W, ((residualPartners A R s).card : ℝ) ≤ δ*A.card/8)
    (L : Family → Family) (K C h m : ℚ≥0) (hh : 0 < h) (hm : 0 < m)
    (hmin : ∀ I ∈ P, m ≤ (I.card : ℚ≥0)) :
    let active := fun s => activePieces A P s (δ/8)
    let S := fun X => W.filter (fun s => X ∈ active s)
    (∀ s ∈ W, ∀ X ∈ active s,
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
  apply piece_assigned_group_model_growth V p active S L Z hZ (hK p hpW Z hZ).1
    K C h m hh hm
  · intro s hs
    have h := (hp s (hV hs)).2
    rwa [(mem_filter.mp hs).2] at h
  · intro I hI
    exact hmin I (mem_filter.mp hI).1
  · exact fun s hs => hK s (hout s hs)
  · exact fun s hs => hlarge s (hout s hs)

end PSCC

