import PSCC

namespace PSCC
open Finset

/-- All anchors available from representations of s and a fixed matching row. -/
def graphAnchors (A : Family) (s v : ℤ) : Family :=
  (partners A s).image (fun x => v-x)

theorem graphAnchors_card (A : Family) (s v : ℤ) :
    (graphAnchors A s v).card = (partners A s).card := by
  apply card_image_of_injOn
  intro x _ y _ h
  dsimp at h
  omega

theorem graphAnchors_mem_universe (A : Family) (s v m : ℤ)
    (bounds : ∀ x ∈ A, 0 ≤ x ∧ x ≤ m) (hv0 : 0 ≤ v) (hv1 : v ≤ 2*m) :
    graphAnchors A s v ⊆ Icc (-m) (2*m) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hx0,hx1⟩ := bounds x (mem_filter.mp hx).1
  apply mem_Icc.mpr
  omega

theorem graphAnchors_good (A : Family) (s v d a : ℤ) (hs : v+d=s)
    (ha : a ∈ graphAnchors A s v) :
    v-a ∈ A ∧ d+a ∈ A ∧ (v-a)+(d+a)=s := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
  refine ⟨?_,?_,by omega⟩
  · convert hx1 using 1; omega
  · convert hx2 using 1; omega

/-- One successful anchor for each target, from common sampled anchor list H,
gives the cover by retaining the available entries of both sampled lists. -/
theorem graph_cover_from_anchor_hits (A targets rows diffs H : Family)
    (v d : ℤ → ℤ)
    (hmatch : ∀ s ∈ targets, v s ∈ rows ∧ d s ∈ diffs ∧ v s+d s=s)
    (hit : ∀ s ∈ targets, ∃ a ∈ H, a ∈ graphAnchors A s (v s)) :
    ∃ B ⊆ A, B.card ≤ H.card * (rows.card + diffs.card) ∧
      ∀ s ∈ targets, ∃ x ∈ B, ∃ y ∈ B, x+y=s := by
  let L := ((rows ×ˢ H).image (fun p : ℤ × ℤ => p.1-p.2)).filter (· ∈ A)
  let R := ((diffs ×ˢ H).image (fun p : ℤ × ℤ => p.1+p.2)).filter (· ∈ A)
  refine ⟨L ∪ R, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_union.mp hx with hl | hr
    · exact (mem_filter.mp hl).2
    · exact (mem_filter.mp hr).2
  · have hl : L.card ≤ rows.card * H.card := by
      exact (card_filter_le _ _).trans (card_image_le.trans_eq (card_product rows H))
    have hr : R.card ≤ diffs.card * H.card := by
      exact (card_filter_le _ _).trans (card_image_le.trans_eq (card_product diffs H))
    exact (card_union_le _ _).trans ((Nat.add_le_add hl hr).trans_eq (by ring))
  · intro s hs
    obtain ⟨hv,hd,he⟩ := hmatch s hs
    obtain ⟨a,ha,hgood⟩ := hit s hs
    obtain ⟨hl,hr,he'⟩ := graphAnchors_good A s (v s) (d s) a he hgood
    refine ⟨v s-a, mem_union_left _ ?_, d s+a, mem_union_right _ ?_, he'⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨(v s,a),mem_product.mpr ⟨hv,ha⟩,rfl⟩,hl⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨(d s,a),mem_product.mpr ⟨hd,ha⟩,rfl⟩,hr⟩

theorem graph_anchor_universe_card (m : ℤ) (hm : 0 ≤ m) :
    ((Icc (-m) (2*m)).card : ℤ) = 3*m+1 := by
  rw [Int.card_Icc_of_le (-m) (2*m) (by omega : -m ≤ 2*m+1)]
  omega

end PSCC

