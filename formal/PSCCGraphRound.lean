import PSCCRepair
import PSCCManyHits
import PSCCExceptionAnchors
import PSCCExceptionGraph

namespace PSCC
open Finset
open scoped BigOperators

/-- Cover one supplied high-degree portion of an exceptional target graph.
The three logarithmic budgets pay for rows, differences, and anchors. -/
theorem graph_exceptional_cover_round (A T X E : Family) (N : ℤ → Family)
    (m : ℤ) (hm : 0 ≤ m) (k b : ℕ) (hb : 0 < b)
    (pRow pDiff pAnchor : ℝ)
    (hr0 : 0 < pRow) (hr1 : pRow ≤ 1) (hd0 : 0 < pDiff) (hd1 : pDiff ≤ 1)
    (ha0 : 0 < pAnchor) (ha1 : pAnchor ≤ 1)
    (hX : X.Nonempty) (hT : T.Nonempty) (hE : E.Nonempty)
    (boundsA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m)
    (boundsX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ 2*m)
    (subN : ∀ s ∈ T, N s ⊆ X)
    (rowBudget : ⌈(Real.log T.card+1)/pRow⌉₊ ≤ b)
    (degree : ∀ s ∈ T, pRow * X.card + ((k*b : ℕ) : ℝ) ≤ ((N s).card : ℝ))
    (diffSub : ∀ s ∈ T, ∀ v ∈ N s, s-v ∈ E)
    (diffDensity : pDiff * E.card ≤ (k : ℝ))
    (anchorDensity : ∀ s ∈ T,
      pAnchor * ((Icc (-m) (2*m)).card : ℕ) ≤ ((partners A s).card : ℝ)) :
    ∃ B ⊆ A, B.card ≤ ⌈(Real.log T.card+1)/pAnchor⌉₊ *
      (k*b + ⌈(Real.log T.card+1)/pDiff⌉₊) ∧
      ∀ s ∈ T, ∃ a ∈ B, ∃ c ∈ B, a+c=s := by
  classical
  obtain ⟨rows,hrows,hrowsCard,hrowsHits⟩ :=
    finite_many_hits_log X T N k b pRow hb hr0 hr1 hX hT rowBudget subN degree
  obtain ⟨diffs,_,hdiffsCard,hdiffsHits⟩ :=
    finite_neighbor_differences_hit T rows E N pDiff hd0 hd1 hE hT
      (fun s hs v hv => diffSub s hs v (mem_inter.mp hv).2)
      (by
        intro s hs
        exact diffDensity.trans (by exact_mod_cast hrowsHits s hs))
  let v : ℤ → ℤ := fun s => if hs : s ∈ T then Classical.choose (hdiffsHits s hs) else 0
  let d : ℤ → ℤ := fun s => s-v s
  have hv (s : ℤ) (hs : s ∈ T) : v s ∈ rows ∩ N s ∧ d s ∈ diffs := by
    simpa only [v,d,dif_pos hs] using Classical.choose_spec (hdiffsHits s hs)
  let U := Icc (-m) (2*m)
  have hU : U.Nonempty := ⟨0,mem_Icc.mpr ⟨by omega,by omega⟩⟩
  have anchorSub : ∀ s ∈ T, graphAnchors A s (v s) ⊆ U := by
    intro s hs
    have hh := boundsX (v s) (hrows (mem_inter.mp (hv s hs).1).1)
    exact graphAnchors_mem_universe A s (v s) m boundsA hh.1 hh.2
  obtain ⟨H,_,hHCard,hHits⟩ := finite_hitting_set_log U T
    (fun s => graphAnchors A s (v s)) pAnchor ha0 ha1 hU hT anchorSub
    (by intro s hs; rw [graphAnchors_card]; exact anchorDensity s hs)
  obtain ⟨B,hBA,hBCard,hcover⟩ := graph_cover_from_anchor_hits A T rows diffs H v d
    (fun s hs => ⟨(mem_inter.mp (hv s hs).1).1,(hv s hs).2,by dsimp [d]; omega⟩) hHits
  exact ⟨B,hBA,hBCard.trans (Nat.mul_le_mul hHCard (Nat.add_le_add hrowsCard hdiffsCard)),hcover⟩

/-- Iteration of a uniform one-round cover on every residual target set. -/
theorem graph_iterate_fraction_cover (A T : Family) (C : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (steps : ℕ)
    (roundStep : ∀ S ⊆ T, ∃ B ⊆ A, ∃ R ⊆ S, B.card ≤ C ∧
      (R.card : ℝ) ≤ α * S.card ∧
      ∀ s ∈ S \ R, ∃ x ∈ B, ∃ y ∈ B, x+y=s) :
    ∃ B ⊆ A, ∃ R ⊆ T, B.card ≤ steps*C ∧ (R.card : ℝ) ≤ α^steps*T.card ∧
      ∀ s ∈ T \ R, ∃ x ∈ B, ∃ y ∈ B, x+y=s := by
  induction steps with
  | zero =>
    refine ⟨∅,empty_subset _,T,Subset.rfl,by simp,by simp,?_⟩
    intro s hs
    exact False.elim ((mem_sdiff.mp hs).2 (mem_sdiff.mp hs).1)
  | succ j ih =>
    obtain ⟨B,hB,R,hR,hsize,hremain,hcovered⟩ := ih
    obtain ⟨B',hB',R',hR',hsize',hremain',hcovered'⟩ := roundStep R hR
    refine ⟨B ∪ B',union_subset hB hB',R',hR'.trans hR,?_,?_,?_⟩
    · exact (card_union_le _ _).trans ((Nat.add_le_add hsize hsize').trans_eq (by ring))
    · calc
        _ ≤ α * R.card := hremain'
        _ ≤ α * (α^j*T.card) := mul_le_mul_of_nonneg_left hremain hα
        _ = _ := by rw [pow_succ']; ring
    · intro s hs
      obtain ⟨hsT,hsR'⟩ := mem_sdiff.mp hs
      by_cases hsR : s ∈ R
      · obtain ⟨x,hx,y,hy,he⟩ := hcovered' s (mem_sdiff.mpr ⟨hsR,hsR'⟩)
        exact ⟨x,mem_union_right _ hx,y,mem_union_right _ hy,he⟩
      · obtain ⟨x,hx,y,hy,he⟩ := hcovered s (mem_sdiff.mpr ⟨hsT,hsR⟩)
        exact ⟨x,mem_union_left _ hx,y,mem_union_left _ hy,he⟩

theorem graph_iterate_fraction_cover_all (A T : Family) (C : ℕ) (α : ℝ)
    (hα : 0 ≤ α) (steps : ℕ) (small : α^steps*T.card < 1)
    (roundStep : ∀ S ⊆ T, ∃ B ⊆ A, ∃ R ⊆ S, B.card ≤ C ∧
      (R.card : ℝ) ≤ α * S.card ∧
      ∀ s ∈ S \ R, ∃ x ∈ B, ∃ y ∈ B, x+y=s) :
    ∃ B ⊆ A, B.card ≤ steps*C ∧ ∀ s ∈ T, ∃ x ∈ B, ∃ y ∈ B, x+y=s := by
  obtain ⟨B,hB,R,_,hsize,hremain,hcovered⟩ :=
    graph_iterate_fraction_cover A T C α hα steps roundStep
  have hc : (R.card : ℝ) < 1 := hremain.trans_lt small
  have hn : R.card < 1 := by exact_mod_cast hc
  have hempty : R = ∅ := card_eq_zero.mp (by omega)
  rw [hempty, sdiff_empty] at hcovered
  exact ⟨B,hB,hsize,hcovered⟩

end PSCC


namespace PSCC
open Finset

/-- Cover a graph of exceptional sums, keeping all numerical budgets
    explicit. Graph rounds use disjoint logarithmic blocks of rows,
    giving the distinct hits that the difference stage needs. -/
theorem graph_exceptional_cover_finite (A T E : Family) (m : ℤ)
    (boundsA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ m)
    (boundsT : ∀ s ∈ T, 0 ≤ s ∧ s ≤ 2*m)
    (even : ∀ s ∈ T, ∀ t ∈ T, s-t ∈ E ↔ t-s ∈ E)
    (hm : 0 ≤ m) (I : ℝ) (hI : 1 ≤ I)
    (bind : ∀ U ⊆ T, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) → (U.card:ℝ) ≤ I)
    (k b base steps : ℕ) (_hk : 0 < k) (hb : 0 < b)
    (baseI : 2*I ≤ (base:ℝ)) (baseRows : ((k*b:ℕ):ℝ) ≤ (base:ℝ)/(8*I))
    (pDiff pAnchor : ℝ) (hd0 : 0 < pDiff) (hd1 : pDiff ≤ 1) (ha0 : 0 < pAnchor) (ha1 : pAnchor ≤ 1)
    (diffDensity : pDiff * E.card ≤ (k:ℝ))
    (anchorDensity : ∀ s ∈ T, pAnchor*((Icc (-m) (2*m)).card:ℕ) ≤ ((partners A s).card:ℝ))
    (rowBudget : ⌈(Real.log T.card+1)/(1/(8*I))⌉₊ ≤ b)
    (rounds : (1-1/(4*I))^steps*T.card < 1) :
    ∃ B ⊆ A, B.card ≤ steps *
      (2*base + ⌈(Real.log T.card+1)/pAnchor⌉₊ * (k*b + ⌈(Real.log T.card+1)/pDiff⌉₊)) ∧
      ∀ s ∈ T, CoversSum B s := by
  classical
  let α := 1-1/(4*I)
  have Ip : 0 < I := by linarith
  have α0 : 0 ≤ α := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  let pRow := 1/(8*I)
  have hr0 : 0 < pRow := by unfold pRow; positivity
  have hr1 : pRow ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have rep (s : ℤ) (hs : s ∈ T) : CoversSum A s := by
    have hu : (Icc (-m) (2*m)).Nonempty := ⟨0,mem_Icc.mpr ⟨by linarith, by linarith⟩⟩
    have hh := anchorDensity s hs
    have pos : 0 < ((partners A s).card:ℝ) := (mul_pos ha0
      (Nat.cast_pos.mpr (card_pos.mpr hu))).trans_le hh
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    exact ⟨x,(mem_filter.mp hx).1,s-x,(mem_filter.mp hx).2,by omega⟩
  apply graph_iterate_fraction_cover_all A T _ α α0 steps rounds
  intro X hX
  by_cases sm : X.card < base
  · obtain ⟨B,hB,_,cb,cov⟩ := repair_uncovered A X ∅ (empty_subset _) (fun s hs => rep s (hX hs))
    have cap : B.card ≤ 2*base := by
      have hh := card_le_card (filter_subset (fun s => ¬CoversSum ∅ s) X)
      simp only [card_empty,zero_add] at cb
      exact cb.trans (Nat.mul_le_mul_left 2 (hh.trans sm.le))
    exact ⟨B,hB,∅,empty_subset _,cap.trans (Nat.le_add_right _ _),
      by simp [mul_nonneg α0],fun s hs => cov s (mem_sdiff.mp hs).1⟩
  have xb : (base:ℝ) ≤ X.card := Nat.cast_le.mpr (le_of_not_gt sm)
  let adj (s t : ℤ) := s ∈ T ∧ t ∈ T ∧ s ≠ t ∧ s-t ∈ E
  let N (s : ℤ) := X.filter (adj s)
  have sym : Symmetric adj := by
    intro x y h
    exact ⟨h.2.1,h.1,Ne.symm h.2.2.1,(even x h.1 y h.2.1).mp h.2.2.2⟩
  let H := X.filter (fun x => (X.card:ℝ)/(4*I) ≤ (N x).card)
  have high : (X.card:ℝ)/(4*I) ≤ H.card := by
    refine graph_high_degree_of_independent_bound X adj sym I hI (baseI.trans xb) ?_
    intro U hU h
    exact bind U (hU.trans hX) (fun s hs t ht ne rel =>
      h s hs t ht ne ⟨hX (hU hs),hX (hU ht),ne,rel⟩)
  have xp : 0 < (X.card:ℝ) := by linarith
  have hp : H.Nonempty := card_pos.mp (Nat.cast_pos.mp ((div_pos xp (by positivity)).trans_le high))
  have ep : E.Nonempty := by
    obtain ⟨s,hs⟩ := hp
    have hh := (mem_filter.mp hs).2
    have pos := (div_pos xp (by positivity : 0 < 4*I)).trans_le hh
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    exact ⟨s-v,(mem_filter.mp hv).2.2.2.2⟩
  have capLog (p : ℝ) (hp : 0 < p) :
      ⌈(Real.log H.card+1)/p⌉₊ ≤ ⌈(Real.log T.card+1)/p⌉₊ := by
    have cp : 0 < (H.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ‹H.Nonempty›)
    refine Nat.ceil_mono (div_le_div_of_nonneg_right (add_le_add_right
      (Real.log_le_log cp (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans hX)))) _) hp.le)
  obtain ⟨B,hB,bc,cover⟩ := graph_exceptional_cover_round A H X E N m hm k b hb
    pRow pDiff pAnchor hr0 hr1 hd0 hd1 ha0 ha1 (card_pos.mp (Nat.cast_pos.mp xp)) hp ep
    boundsA (fun x hx => boundsT x (hX hx)) (fun _ _ => filter_subset _ _)
    ((capLog pRow hr0).trans rowBudget) (by
      intro s hs
      have row := (mem_filter.mp hs).2
      have hh : ((k*b:ℕ):ℝ) ≤ (X.card:ℝ)/(8*I) :=
        baseRows.trans (div_le_div_of_nonneg_right xb (by positivity))
      have eq : pRow*X.card + (X.card:ℝ)/(8*I) = (X.card:ℝ)/(4*I) := by
        dsimp [pRow]; field_simp; ring
      rw [← eq] at row
      exact (add_le_add_left hh _).trans row)
    (fun s _ v hv => (mem_filter.mp hv).2.2.2.2) diffDensity
    (fun s hs => anchorDensity s (hX (mem_filter.mp hs).1))
  have size := bc.trans (Nat.mul_le_mul (capLog pAnchor ha0) (Nat.add_le_add_left (capLog pDiff hd0) _))
  have rem : ((X\H).card:ℝ) ≤ α*X.card := by
    rw [card_sdiff (filter_subset _ _),Nat.cast_sub (card_le_card (filter_subset _ _))]
    dsimp [α]
    convert sub_le_sub_left high (X.card:ℝ) using 1
    ring
  refine ⟨B,hB,X\H,sdiff_subset,size.trans (Nat.le_add_left _ _),rem,?_⟩
  intro s hs
  have h : s ∈ H := by
    by_cases hn : s ∈ H
    · exact hn
    · exact False.elim ((mem_sdiff.mp hs).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,hn⟩))
  exact cover s h

end PSCC
