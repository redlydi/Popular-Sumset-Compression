import PSCCActualRun
import PSCCRootSeedLaw

namespace PSCC
open Finset MeasureTheory
open scoped Pointwise

abbrev TorusVec (d : ℕ) := Fin d → UnitAddCircle
abbrev PlacementSample (d : ℕ) (X : Family) :=
  ((TorusVec d × TorusVec d) × TorusVec d) × RootSeed X

theorem paperPartnerWindows_relation_measurable (d : ℕ)
    (V : Set (TorusVec d)) (hV : MeasurableSet V) (u : ℕ → ℤ) (j : ℕ) :
    MeasurableSet {z : TorusVec d × TorusVec d |
      z.2 ∈ paperPartnerWindows V (fun i => torusFreqHom z.1 (u i)) j} := by
  induction j with
  | zero => exact hV.preimage measurable_snd
  | succ j ih =>
    let f := fun z : TorusVec d × TorusVec d => (z.1,z.2 - torusFreqHom z.1 (u j))
    have mf : Measurable f := measurable_fst.prodMk
      (measurable_snd.sub ((torusFreqHom_continuous (u j)).measurable.comp measurable_fst))
    have eq : {z : TorusVec d × TorusVec d |
        z.2 ∈ paperPartnerWindows V (fun i => torusFreqHom z.1 (u i)) (j+1)} =
      {z | z.2 ∈ paperPartnerWindows V (fun i => torusFreqHom z.1 (u i)) j} ∪
        f ⁻¹' {z | z.2 ∈ paperPartnerWindows V (fun i => torusFreqHom z.1 (u i)) j} := by
      ext z
      simp only [paperPartnerWindows, nextWindow, Set.mem_setOf_eq,Set.mem_union,
        Set.mem_preimage,f,Set.mem_image]
      constructor
      · rintro (h | ⟨x,h,hx⟩)
        · exact Or.inl h
        · exact Or.inr (by rw [← hx,add_sub_cancel_right]; exact h)
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨_,h,sub_add_cancel _ _⟩
    rw [eq]
    exact ih.union (ih.preimage mf)

theorem torusBaseBox_measurable (d : ℕ) (w r : Fin d → ℝ)
    (h : ∀ i, 0 ≤ w i+4*r i ∧ w i+4*r i ≤ 1) :
    MeasurableSet (torusBaseBox d w r) := by
  unfold torusBaseBox
  refine MeasurableSet.pi (Set.to_countable _) (fun i _ => ?_)
  rw [show w i+2*r i = -2*r i+(w i+4*r i) by ring]
  exact unitTorusImageIcc_measurable _ _ (h i).1 (h i).2

/-- The actual list is measurable in the user's continuously sampled
    coordinate history and two biases, with one independent finite seed. -/
theorem paperPlacementList_measurable {d : ℕ} (i₀ : Fin d)
    (m : Fin d → ℕ) (D a : ℕ) (A S Q X : Family)
    (E T : ℕ → Family) (u : ℕ → ℤ) (r : Fin d → ℝ)
    (hW : ∀ i, 0 ≤ 1/(m i:ℝ)+4*r i ∧ 1/(m i:ℝ)+4*r i ≤ 1) :
    letI : MeasurableSpace (RootSeed X) := ⊤
    letI : MeasurableSpace Family := ⊤
    Measurable (fun z : PlacementSample d X =>
      paperPlacementList i₀ m D a A S Q X E T u r z.1.1.1 z.1.1.2 z.1.2 z.2) := by
  classical
  let G := TorusVec d
  let Ω := PlacementSample d X
  letI : MeasurableSpace (RootSeed X) := ⊤
  letI : MeasurableSpace Family := ⊤
  letI : MeasurableSpace ↥X.powerset := ⊤
  letI : MeasurableSpace (Option ℤ) := ⊤
  letI : MeasurableSingletonClass (RootSeed X) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass Family := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass ↥X.powerset := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass (Option ℤ) := ⟨fun _ => trivial⟩
  let α (z : Ω) : G := z.1.1.1
  let β (z : Ω) : G := z.1.1.2
  let ζ (z : Ω) : G := z.1.2
  let seed (z : Ω) := z.2
  have ma : Measurable α := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have mb : Measurable β := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have mz : Measurable ζ := measurable_snd.comp measurable_fst
  have ms : Measurable seed := measurable_snd
  let block (b : TorusBlocks i₀ m a) := torusBlockOrigin i₀ m (2^D) a b
  let first (b : TorusBlocks i₀ m a) (z : Ω) := blockFirstList u T
    (chosenBlockRoot i₀ m (2^D) a X r (α z) (β z) (seed z) b) D
  have fme (b : TorusBlocks i₀ m a) : Measurable (first b) := by
    let Y (z : Ω) := blockCandidates i₀ m (2^D) a X r (α z) (β z) b
    have H (x : ℤ) (_ : x ∈ X) :
        MeasurableSet {z : Ω | torusFreqHom (α z) x+β z ∈ torusCandidateBox (block b) r} :=
      (torusCandidateBox_measurable _ _).preimage
        (((torusFreqHom_continuous x).measurable.comp ma).add mb)
    have mY : Measurable Y := rootCandidates_measurable X _ H
    exact (measurable_of_countable (fun z : RootSeed X × ↥X.powerset =>
      blockFirstList u T (rootChoice X z.1 z.2) D)).comp (ms.prodMk mY)
  let Y := paperPartnerCandidates S Q E u
  let V := torusBaseBox d (fun i => 1/(m i:ℝ)) r
  let W (a : G) := paperPartnerWindows V (fun j => torusFreqHom a (u j))
  let second (j : ℕ) (z : Ω) := pickPartners A
    (windowedDifferences (torusFreqHom (α z)) (ζ z) (Y j) (W (α z) j)) (T j)
  have sme (j : ℕ) : Measurable (second j) := by
    have H (y : ℤ) (_ : y ∈ Y j) : MeasurableSet
        {z : Ω | torusFreqHom (α z) y+ζ z ∈ W (α z) j} :=
      (paperPartnerWindows_relation_measurable d V (torusBaseBox_measurable _ _ _ hW) u j).preimage
        (ma.prodMk (((torusFreqHom_continuous y).measurable.comp ma).add mz))
    let P (z : Ω) (y : ℤ) := torusFreqHom (α z) y+ζ z ∈ W (α z) j
    have mf := finite_filter_measurable (Y j) P H
    exact (measurable_of_countable (fun U : Family => pickPartners A U (T j))).comp mf
  let combine (p : (TorusBlocks i₀ m a → Family) × (Fin (D+1) → Family)) : Family :=
    univ.biUnion p.1 ∪ univ.biUnion p.2
  have comb : Measurable combine := measurable_of_countable _
  have f1 : Measurable (fun z => fun b => first b z) := measurable_pi_lambda _ fme
  have f2 : Measurable (fun z => fun j : Fin (D+1) => second j.val z) :=
    measurable_pi_lambda _ (fun j => sme j.val)
  convert comb.comp (f1.prodMk f2) using 1
  funext z
  change _ ∪ ((range (D+1)).biUnion fun j => second j z) =
    _ ∪ (univ : Finset (Fin (D+1))).biUnion fun j => second j z
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,hx⟩
  · intro hx
    obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j.val,mem_range.mpr j.isLt,hx⟩

end PSCC

namespace PSCC
open Finset MeasureTheory
open scoped Pointwise

/-- The second list alone is measurable when the frequency and second
    bias are passed jointly. -/
theorem paperSecondList_measurable (d : ℕ) (A S Q : Family) (E T : ℕ → Family)
    (u : ℕ → ℤ) (D : ℕ) (V : Set (TorusVec d)) (hV : MeasurableSet V) :
    letI : MeasurableSpace Family := ⊤
    Measurable (fun z : TorusVec d × TorusVec d =>
      sharedPartnerList (torusFreqHom z.1) z.2 A (paperPartnerCandidates S Q E u) T
        (paperPartnerWindows V (fun j => torusFreqHom z.1 (u j))) D) := by
  classical
  let G := TorusVec d
  letI : MeasurableSpace Family := ⊤
  letI : MeasurableSingletonClass Family := ⟨fun _ => trivial⟩
  let Y := paperPartnerCandidates S Q E u
  let W (a : G) := paperPartnerWindows V (fun j => torusFreqHom a (u j))
  let second (j : ℕ) (z : G × G) := pickPartners A
    (windowedDifferences (torusFreqHom z.1) z.2 (Y j) (W z.1 j)) (T j)
  have sme (j : ℕ) : Measurable (second j) := by
    have H (y : ℤ) (_ : y ∈ Y j) : MeasurableSet
        {z : G × G | torusFreqHom z.1 y+z.2 ∈ W z.1 j} :=
      (paperPartnerWindows_relation_measurable d V hV u j).preimage
        (measurable_fst.prodMk (((torusFreqHom_continuous y).measurable.comp measurable_fst).add measurable_snd))
    let P (z : G × G) (y : ℤ) := torusFreqHom z.1 y+z.2 ∈ W z.1 j
    have mf := finite_filter_measurable (Y j) P H
    exact (measurable_of_countable (fun U : Family => pickPartners A U (T j))).comp mf
  let combine (p : Fin (D+1) → Family) : Family := univ.biUnion p
  have H := (measurable_of_countable combine).comp
    (measurable_pi_lambda _ (fun j : Fin (D+1) => sme j.val))
  convert H using 1
  funext z
  change ((range (D+1)).biUnion fun j => second j z) =
    (univ : Finset (Fin (D+1))).biUnion fun j => second j z
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨⟨j,mem_range.mp hj⟩,mem_univ _,hx⟩
  · intro hx
    obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j.val,mem_range.mpr j.isLt,hx⟩

end PSCC
