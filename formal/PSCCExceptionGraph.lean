import PSCC
namespace PSCC
open Finset

/-- A graph with average degree at least v/I−1 on v≥2I vertices has at
least v/(4I) vertices of degree at least v/(4I). -/
theorem graph_high_degree_fraction {X : Type*} (V : Finset X) (d : X → ℝ)
    (I : ℝ) (hI : 0 < I) (hV : 2*I ≤ (V.card : ℝ))
    (hdeg : ∀ x ∈ V, d x ≤ V.card)
    (havg : (V.card : ℝ) * ((V.card : ℝ)/I-1) ≤ ∑ x ∈ V, d x) :
    (V.card : ℝ)/(4*I) ≤ ((V.filter (fun x => (V.card : ℝ)/(4*I) ≤ d x)).card : ℝ) := by
  classical
  let v : ℝ := V.card
  let a := v/(4*I)
  let H := V.filter (fun x => a ≤ d x)
  have hv : 0 < v := by
    change 0 < (V.card : ℝ)
    linarith
  have ha : 0 < a := div_pos hv (by positivity)
  have hia : 4*I*a = v := by
    dsimp [a]
    field_simp [hI.ne']
  have hlow : 2*a ≤ v/I - 1 := by
    have e : v/I = 4*a := by
      dsimp [a]
      field_simp [hI.ne'];
      ring
    have hhalf : 1 ≤ 2*a := by
      dsimp [a]
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity)).mpr
      change 1*(4*I) ≤ 2*(V.card : ℝ)
      linarith
    linarith only [e,hhalf]
  have hed (x : X) (hx : x ∈ V) :
      d x ≤ (if x ∈ H then v else 0)+a := by
    by_cases h : x ∈ H
    · simp only [if_pos h]
      exact (hdeg x hx).trans (le_add_of_nonneg_right ha.le)
    · simp only [if_neg h, zero_add]
      exact (lt_of_not_ge (fun e => h (mem_filter.mpr ⟨hx,e⟩))).le
  have hab := sum_le_sum hed
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hab
  have hh : V.filter (fun x => x ∈ H) = H := by
    ext x
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hh] at hab
  have hlo := mul_le_mul_of_nonneg_left hlow hv.le
  change v*(v/I-1) ≤ _ at havg
  change _ ≤ (H.card : ℝ)*v+v*a at hab
  change a ≤ (H.card : ℝ)
  apply (mul_le_mul_right hv).mp
  nlinarith only [hlo,havg,hab]

end PSCC


namespace PSCC
open Finset

/-- Direct greedy/dominating-set version, without a Turán or mean degree
premise. Degree is counted inside the specified induced vertex set. -/
theorem graph_high_degree_of_independent_bound {X : Type*} (V : Finset X)
    (adj : X → X → Prop) [DecidableRel adj] (symm : Symmetric adj)
    (I : ℝ) (hI : 1 ≤ I) (hV : 2*I ≤ (V.card : ℝ))
    (hind : ∀ S ⊆ V, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ adj x y) → (S.card : ℝ) ≤ I) :
    (V.card : ℝ)/(4*I) ≤
      ((V.filter (fun x => (V.card : ℝ)/(4*I) ≤ (V.filter (adj x)).card)).card : ℝ) := by
  classical
  let v : ℝ := V.card
  let a := v/(4*I)
  let d (x : X) := (V.filter (adj x)).card
  let H := V.filter (fun x => a ≤ (d x : ℝ))
  let L := V.filter (fun x => ¬ a ≤ (d x : ℝ))
  let Independent (S : Finset X) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ adj x y
  let P := L.powerset.filter Independent
  have hP : P.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Independent]⟩⟩
  obtain ⟨S, hS, hmax⟩ := P.exists_max_image (fun S => S.card) hP
  obtain ⟨hsL, hsind⟩ := mem_filter.mp hS
  have hSL := mem_powerset.mp hsL
  let K (x : X) := V.filter (fun y => x = y ∨ adj x y)
  have hc : L ⊆ S.biUnion K := by
    intro x hxL
    have hxV : x ∈ V := (mem_filter.mp hxL).1
    by_cases hxS : x ∈ S
    · exact mem_biUnion.mpr ⟨x,hxS,mem_filter.mpr ⟨hxV,Or.inl rfl⟩⟩
    · by_contra hno
      have hbad (y : X) (hy : y ∈ S) : ¬ adj y x :=
        fun e => hno (mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hxV,Or.inr e⟩⟩)
      have hind' : Independent (insert x S) := by
        intro y hy z hz hne
        rcases mem_insert.mp hy with rfl | hy
        · rcases mem_insert.mp hz with rfl | hz
          · exact (hne rfl).elim
          · exact fun e => hbad z hz (symm e)
        · rcases mem_insert.mp hz with hz' | hz
          · subst z
            exact hbad y hy
          · exact hsind y hy z hz hne
      have hins : insert x S ∈ P :=
        mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hxL hSL),hind'⟩
      have hm := hmax _ hins
      rw [card_insert_of_not_mem hxS] at hm
      omega
  have hb (x : X) (hx : x ∈ S) : ((K x).card : ℝ) ≤ a+1 := by
    have hsub : K x ⊆ insert x (V.filter (adj x)) := by
      intro y hy
      obtain ⟨hyV,e⟩ := mem_filter.mp hy
      exact mem_insert.mpr (e.elim (fun h => Or.inl h.symm) (fun h => Or.inr (mem_filter.mpr ⟨hyV,h⟩)))
    have hh : ((K x).card : ℝ) ≤ (d x : ℝ)+1 := by
      exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
    have ha := (lt_of_not_ge (mem_filter.mp (hSL hx)).2).le
    linarith
  have hl : (L.card : ℝ) ≤ (S.card : ℝ)*(a+1) := by
    have hh : (L.card : ℝ) ≤ ∑ x ∈ S, ((K x).card : ℝ) := by
      exact_mod_cast (card_le_card hc).trans card_biUnion_le
    refine hh.trans ((sum_le_sum hb).trans ?_)
    rw [sum_const, nsmul_eq_mul]
  have hi := hind S (hSL.trans (filter_subset _ _)) hsind
  have hv : 0 ≤ v := by unfold v; positivity
  have ha : 0 ≤ a := div_nonneg hv (by linarith)
  have hi' := mul_le_mul_of_nonneg_right hi (show 0 ≤ a+1 by linarith)
  have hae : 4*I*a = v := by
    dsimp [a]
    field_simp [show I ≠ 0 by linarith]
  have hev : (H.card : ℝ)+(L.card : ℝ) = v := by
    have hh : H.card + L.card = V.card :=
      filter_card_add_filter_neg_card_eq_card (s := V) (p := fun x => a ≤ (d x : ℝ))
    change (H.card : ℝ) + (L.card : ℝ) = (V.card : ℝ)
    exact_mod_cast hh
  have hIa := mul_le_mul_of_nonneg_right hI ha
  change a ≤ (H.card : ℝ)
  change 2*I ≤ v at hV
  nlinarith only [hl, hi', hae, hev, hIa, hV]

end PSCC

