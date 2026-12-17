import PSCCEnergy
import PSCCPivots
namespace PSCC
open Finset
open scoped BigOperators

noncomputable def activePieces (A : Family) (P : Finset Family) (s : ℤ) (ξ : ℝ) : Finset Family :=
  P.filter (fun X => ξ*(X.card : ℝ) ≤ (((partners A s) ∩ X).card : ℝ))

theorem residual_partner_first_card (A R : Family) (hRA : R ⊆ A) (s : ℤ) :
    (residualPartners A R s).card = (partners A s ∩ R).card := by
  refine card_bij (fun a _ => s-a) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hRA hb, by simpa only [sub_sub_cancel] using ha⟩,hb⟩
  · intro a _ b _ he
    dsimp at he
    omega
  · intro b hb
    obtain ⟨hp,hr⟩ := mem_inter.mp hb
    exact ⟨s-b,mem_filter.mpr ⟨(mem_filter.mp hp).2,by simpa only [sub_sub_cancel] using hr⟩,
      sub_sub_cancel _ _⟩

/-- All first-coordinate supports outside an assigned union lie either
in the residual or in an inactive piece; inactive masses charge ξ|A|. -/
theorem inactive_first_support_bound (A R U : Family) (P : Finset Family)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (s : ℤ) (ξ : ℝ) (hξ : 0 ≤ ξ)
    (includeActive : ∀ X ∈ activePieces A P s ξ, X ⊆ U) :
    (((partners A s \ U).card : ℝ)) ≤
      (((partners A s ∩ R).card : ℝ)) + ξ*A.card := by
  let F := partners A s
  let Q := P \ activePieces A P s ξ
  let G := fun X : Family => F ∩ X
  have hsub : F \ U ⊆ (F ∩ R) ∪ Q.biUnion G := by
    intro x hx
    obtain ⟨hxF,hxU⟩ := mem_sdiff.mp hx
    have hxA := (mem_filter.mp hxF).1
    rw [← part] at hxA
    rcases mem_union.mp hxA with hp | hr
    · obtain ⟨X,hX,hxX⟩ := mem_biUnion.mp hp
      have hinactive : X ∉ activePieces A P s ξ :=
        fun hactive => hxU (includeActive X hactive hxX)
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨X,mem_sdiff.mpr ⟨hX,hinactive⟩,mem_inter.mpr ⟨hxF,hxX⟩⟩)
    · exact mem_union_left _ (mem_inter.mpr ⟨hxF,hr⟩)
  have hQ : Q ⊆ P := sdiff_subset
  have hmass : (∑ X ∈ Q, (X.card : ℝ)) ≤ A.card := by
    have hsum : ∑ X ∈ P, X.card = (P.biUnion id).card := (card_biUnion disj).symm
    have hle : (P.biUnion id).card ≤ A.card := by
      rw [← part]
      exact card_le_card subset_union_left
    have hh := (sum_le_sum_of_subset_of_nonneg hQ
      (fun X _ _ => (Nat.cast_nonneg X.card : (0 : ℝ) ≤ X.card)))
    exact hh.trans (by exact_mod_cast hsum.trans_le hle)
  have hG : ∑ X ∈ Q, ((G X).card : ℝ) ≤ ξ*A.card := by
    calc
      _ ≤ ∑ X ∈ Q, ξ*(X.card : ℝ) := by
        apply sum_le_sum
        intro X hX
        obtain ⟨hp,hi⟩ := mem_sdiff.mp hX
        exact (lt_of_not_ge (fun hh => hi (mem_filter.mpr ⟨hp,hh⟩))).le
      _ = ξ*(∑ X ∈ Q, (X.card : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hmass hξ
  calc
    _ ≤ (((F ∩ R).card : ℝ)) + (∑ X ∈ Q, ((G X).card : ℝ)) := by
      have h := (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_biUnion_le _))
      exact_mod_cast h
    _ ≤ _ := add_le_add_left hG _

theorem active_piece_weight_lower (A R : Family) (P : Finset Family)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (hRA : R ⊆ A) (s : ℤ) (δ : ℝ) (hδ : 0 ≤ δ)
    (popular : δ*A.card ≤ ((partners A s).card : ℝ))
    (residual : ((residualPartners A R s).card : ℝ) ≤ δ*A.card/8) :
    δ*A.card/2 ≤ ∑ X ∈ activePieces A P s (δ/8), (X.card : ℝ) := by
  let Q := activePieces A P s (δ/8)
  let U := Q.biUnion id
  have inc : ∀ X ∈ Q, X ⊆ U := fun X hX x hx => mem_biUnion.mpr ⟨X,hX,hx⟩
  have h := inactive_first_support_bound A R U P part disj s (δ/8) (by positivity) inc
  have hh : ((partners A s).card : ℝ) ≤ (((partners A s \ U).card : ℝ)) + U.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=partners A s) (t:=U))
  have hs : (∑ X ∈ Q, (X.card : ℝ)) = U.card := by
    have hdis : (↑Q : Set Family).PairwiseDisjoint id := fun i hi j hj hij => disj (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    exact_mod_cast (card_biUnion hdis).symm
  have hres : ((partners A s ∩ R).card : ℝ) ≤ δ*A.card/8 := by
    rw [← residual_partner_first_card A R hRA s]
    exact residual
  change δ*A.card/2 ≤ ∑ X ∈ Q, (X.card : ℝ)
  rw [hs]
  linarith

theorem active_group_inside_support (A R : Family) (P : Finset Family) (V : Family)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (hRA : R ⊆ A) (δ : ℝ) (hδ : 0 ≤ δ) (hne : V.Nonempty)
    (popular : ∀ s ∈ V, δ*A.card ≤ ((partners A s).card : ℝ))
    (residual : ∀ s ∈ V, ((residualPartners A R s).card : ℝ) ≤ δ*A.card/8) :
    let Q := V.biUnion (fun s => activePieces A P s (δ/8))
    let U := Q.biUnion id
    U ⊆ A ∧ δ*A.card/2 ≤ (U.card : ℝ) ∧
      ∀ s ∈ V, δ*A.card/2 ≤ ((partners U s).card : ℝ) := by
  intro Q U
  have hsub : Q ⊆ P := by
    intro X hX
    obtain ⟨s,_,hXs⟩ := mem_biUnion.mp hX
    exact (mem_filter.mp hXs).1
  have hUA : U ⊆ A := by
    intro x hx
    obtain ⟨X,hX,hxX⟩ := mem_biUnion.mp hx
    rw [← part]
    exact mem_union_left _ (mem_biUnion.mpr ⟨X,hsub hX,hxX⟩)
  have hInclude s (hs : s ∈ V) : ∀ X ∈ activePieces A P s (δ/8), X ⊆ U :=
    fun X hX x hx => mem_biUnion.mpr ⟨X,mem_biUnion.mpr ⟨s,hs,hX⟩,hx⟩
  refine ⟨hUA,?_,?_⟩
  · obtain ⟨s,hs⟩ := hne
    let B := activePieces A P s (δ/8)
    have hdis : (↑B : Set Family).PairwiseDisjoint id := fun i hi j hj hij => disj (mem_filter.mp hi).1 (mem_filter.mp hj).1 hij
    have hB : B.biUnion id ⊆ U := by
      intro x hx
      obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
      exact hInclude s hs X hX hx
    calc
      _ ≤ ∑ X ∈ B, (X.card : ℝ) :=
        active_piece_weight_lower A R P part disj hRA s δ hδ (popular s hs) (residual s hs)
      _ = ((B.biUnion id).card : ℝ) := by exact_mod_cast (card_biUnion hdis).symm
      _ ≤ _ := by exact_mod_cast card_le_card hB
  · intro s hs
    have h := inactive_first_support_bound A R U P part disj s (δ/8) (by positivity) (hInclude s hs)
    have hres := residual s hs
    rw [residual_partner_first_card A R hRA s] at hres
    have he : ((partners A s).card : ℝ) ≤ ((partners U s).card : ℝ) +
        2*(((partners A s \ U).card : ℝ)) := by
      exact_mod_cast endpoint_loss A U s
    linarith [popular s hs]

theorem active_group_pivots (A R : Family) (P : Finset Family) (V : Family)
    (part : P.biUnion id ∪ R = A) (disj : (↑P : Set Family).PairwiseDisjoint id)
    (hRA : R ⊆ A) (δ : ℝ) (hδ : 0 < δ) (hne : A.Nonempty)
    (popular : ∀ s ∈ V, δ*A.card ≤ ((partners A s).card : ℝ))
    (residual : ∀ s ∈ V, ((residualPartners A R s).card : ℝ) ≤ δ*A.card/8) :
    let active := fun s => activePieces A P s (δ/8)
    ∃ T ⊆ V, (↑T : Set ℤ).PairwiseDisjoint active ∧ (T.card : ℝ) ≤ 2/δ ∧
      ∀ s ∈ V, ∃ t ∈ T, (active s ∩ active t).Nonempty := by
  intro active
  have hn : (0 : ℝ) < A.card := by exact_mod_cast card_pos.mpr hne
  have htotal : (∑ X ∈ P, (X.card : ℝ)) ≤ A.card := by
    have hh := (card_biUnion disj).symm.trans_le (card_le_card (show P.biUnion id ⊆ A by
      rw [← part]
      exact subset_union_left))
    exact_mod_cast hh
  obtain ⟨T,hTV,hdis,hcard,hh⟩ :=
    weighted_pivot_packing V P active (fun X => (X.card : ℝ)) (δ*A.card/2)
      (by positivity) (fun _ _ => Nat.cast_nonneg _) (fun _ _ => filter_subset _ _)
      (fun s hs => active_piece_weight_lower A R P part disj hRA s δ hδ.le (popular s hs) (residual s hs))
  refine ⟨T,hTV,hdis,?_,?_⟩
  · have hc := hcard.trans htotal
    apply (le_div_iff₀ hδ).mpr
    apply le_of_mul_le_mul_right _ hn
    nlinarith
  · intro s hs
    obtain ⟨t,ht,hi⟩ := hh s hs
    exact ⟨t,ht,not_disjoint_iff_nonempty_inter.mp hi⟩

end PSCC

