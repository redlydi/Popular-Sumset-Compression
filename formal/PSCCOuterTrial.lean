import PSCCLocalInputs
import PSCCPlacementMixture
import PSCCRootInsert
import PSCCPlacementCost

namespace PSCC
open Finset Filter
open scoped Pointwise

attribute [local instance] Classical.propDecidable

/-- Average the concrete one-root-model laws over the normalized top
    pattern draw, preserving the first+second list budget. -/
theorem paper_average_root_trial (A C S Q : Family) (n K η ε : ℝ)
    (hη : 0 < η) (hK : η ≤ K) (hn : 0 < n) (hL : 100 ≤ Real.log n)
    (hC : C.Nonempty) (hCs : (C.card:ℝ) ≤ n)
    (hden : ((diff C Q).card:ℝ)*(η/K) ≤ C.card)
    (allPop : ∀ s ∈ S, η*n ≤ reps C A s)
    (data : PaperTrialSetup A C S Q n K η)
    (size : ℝ)
    (one :
      let k := paperRootLength n K η
      let F := diff C Q
      let X₀ := data.X data.D
      ∀ p : Fin k → ↥F, n^(95/100:ℝ) ≤ (fibre C X₀ F p).card →
        ∃ w : ↥A.powerset → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
          fExp univ w (fun z => (z.val.card:ℝ)) ≤ size ∧
          ∀ s ∈ S, fExp univ w (fun z => missIndicator z.val s) ≤
            ε+2*((((fibre C X₀ F p).filter (fun x => fails A (patternEntries p) (s-x))).card:ℝ) /
              (fibre C X₀ F p).card)) :
    ∃ w : ↥A.powerset → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      fExp univ w (fun z => (z.val.card:ℝ)) ≤ size ∧
      ∀ s ∈ S, fExp univ w (fun z => missIndicator z.val s) ≤
        ε+(8/3)*Real.exp (-η*(paperRootLength n K η:ℝ)) := by
  classical
  let k := paperRootLength n K η
  let F := diff C Q
  let X₀ := data.X data.D
  let Γ := Fin k → ↥F
  let G := (univ : Finset Γ).filter (fun p =>
    (X₀.card:ℝ)*(η/K)^k/4 ≤ (fibre C X₀ F p).card)
  let W := ∑ p ∈ G, ((fibre C X₀ F p).card:ℝ)
  let wz (p : Γ) := ((fibre C X₀ F p).card:ℝ)/W
  let wp (p : Γ) := if p ∈ G then wz p else 0
  have hd (c : ℤ) (hc : c ∈ C) (x : ℤ) (hx : x ∈ X₀) : c-x ∈ F :=
    mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨x,data.xSub data.D le_rfl hx,rfl⟩⟩
  obtain ⟨_,wp0,sumW,root,avg⟩ :=
    paper_root_pattern_law C A X₀ F n K η hn hL hη hK hC hCs hden data.root hd
  have weight (p : Γ) : 0 ≤ wp p := by
    by_cases h : p ∈ G
    · simpa only [wp,if_pos h] using wp0 p h
    · simp [wp,h]
  have sums : ∑ p, wp p = 1 := by
    unfold wp
    rw [← sum_filter]
    simpa [G,wz] using sumW
  let U (p : Γ) := fibre C X₀ F p
  let eps (s : ℤ) (p : Γ) := ε+2*(cost C A X₀ F {s} p/(U p).card)
  obtain ⟨w,hw,sw,costW,missW⟩ :=
    placement_law_mix S wp weight sums (fun z : ↥A.powerset => (z.val.card:ℝ))
      (fun s z => missIndicator z.val s) size eps (by
        intro p hp
        have h : p ∈ G := by
          by_cases h : p ∈ G
          · exact h
          · simp [wp,h] at hp
        obtain ⟨w,hw,sw,cw,mw⟩ := one p (root p h)
        refine ⟨w,hw,sw,cw,fun s hs => (mw s hs).trans_eq ?_⟩
        rw [root_pattern_bad_card])
  refine ⟨w,hw,sw,costW,fun s hs => (missW s hs).trans ?_⟩
  have hh := avg s (allPop s hs)
  change (∑ p ∈ G, wz p*(cost C A X₀ F {s} p/(U p).card)) ≤ _ at hh
  have eq : fExp univ wp (eps s) = ∑ p ∈ G, wz p*eps s p := by
    unfold fExp wp
    calc
      _ = ∑ x : Γ, if x ∈ G then wz x*eps s x else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases h : x ∈ G <;> simp [h]
      _ = _ := by
        have H := sum_filter (s := (univ : Finset Γ)) (p := fun x => x ∈ G)
          (f := fun x => wz x*eps s x)
        have eG : (univ : Finset Γ).filter (fun x => x ∈ G) = G := by ext x; simp
        rw [eG] at H
        exact H.symm
  rw [eq]
  unfold eps
  simp_rw [mul_add]
  rw [sum_add_distrib,← sum_mul]
  have swz : ∑ p ∈ G,wz p = 1 := by simpa [G,wz] using sumW
  rw [swz,one_mul]
  have H := mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)
  have he : (∑ x ∈ G,wz x*(2*(cost C A X₀ F {s} x/(U x).card))) =
      2*∑ x ∈ G,wz x*(cost C A X₀ F {s} x/(U x).card) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [he]
  nlinarith only [H]

end PSCC
