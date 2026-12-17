import PSCCActiveGrouping
import PSCCSparseSection4

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- All repairs for small common-difference pools are paid once per
    ordered pair of pieces. Subsequent growth uses the original pools
    on F, not their potentially smaller restriction to survivors. -/
theorem remove_small_active_pairs (A F : Family) (P : Finset Family)
    (ρ H : ℝ) (cost : ℝ) (hc : 0 ≤ cost)
    (repair : ∀ X ∈ P, ∀ Y ∈ P,
      let SX := F.filter fun s => X ∈ activePieces A P s ρ
      let SY := F.filter fun s => Y ∈ activePieces A P s ρ
      let G := SX∩SY
      ((G-G).card:ℝ) ≤ H →
      ∃ V ⊆ A, (V.card:ℝ) ≤ cost ∧ ∀ s ∈ G, CoversSum V s) :
    ∃ B ⊆ A, ∃ W ⊆ F, (B.card:ℝ) ≤ (P.card:ℝ)^2*cost ∧
      (∀ s ∈ F\W, CoversSum B s) ∧
      ∀ s ∈ W, ∀ X ∈ activePieces A P s ρ, ∀ Y ∈ activePieces A P s ρ,
        let SX := F.filter fun s => X ∈ activePieces A P s ρ
        let SY := F.filter fun s => Y ∈ activePieces A P s ρ
        H < (((SX∩SY)-(SX∩SY)).card:ℝ) := by
  classical
  let S (X : Family) := F.filter fun s => X ∈ activePieces A P s ρ
  let G (p : Family × Family) := S p.1 ∩ S p.2
  let pairs := (P ×ˢ P).filter (fun p => ((G p-G p).card:ℝ) ≤ H)
  let W := F \ pairs.biUnion G
  have one (p : Family × Family) :
      ∃ B ⊆ A, (B.card:ℝ) ≤ cost ∧ (p ∈ pairs → ∀ s ∈ G p, CoversSum B s) := by
    by_cases h : p ∈ pairs
    · obtain ⟨hp,hl⟩ := mem_filter.mp h
      obtain ⟨B,hB,hc,hcover⟩ := repair p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 hl
      exact ⟨B,hB,hc,fun _ => hcover⟩
    · exact ⟨∅,empty_subset _,by simp [hc],fun hp => (h hp).elim⟩
  choose B hB cap covers using one
  let U := pairs.biUnion B
  have hU : U ⊆ A := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact hB p hx
  refine ⟨U,hU,W,sdiff_subset,?_,?_,?_⟩
  · have c : (U.card:ℝ) ≤ ∑ p ∈ pairs, ((B p).card:ℝ) := by exact_mod_cast card_biUnion_le
    have d : (pairs.card:ℝ) ≤ (P.card:ℝ)^2 := by
      have hh := card_filter_le (s:=P ×ˢ P) (fun p => ((G p-G p).card:ℝ) ≤ H)
      rw [card_product] at hh
      exact_mod_cast (show pairs.card ≤ P.card^2 by simpa [pairs,pow_two] using hh)
    exact c.trans ((sum_le_sum (fun p _ => cap p)).trans
      ((by simp : (∑ _p ∈ pairs, cost) = (pairs.card:ℝ)*cost).le.trans
        (mul_le_mul_of_nonneg_right d hc)))
  · intro s hs
    have hn : s ∈ pairs.biUnion G := by
      by_cases hn : s ∈ pairs.biUnion G
      · exact hn
      · exact False.elim ((mem_sdiff.mp hs).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,hn⟩))
    obtain ⟨p,hp,hs⟩ := mem_biUnion.mp hn
    exact coversSum_of_subset (fun x hx => mem_biUnion.mpr ⟨p,hp,hx⟩) (covers p hp s hs)
  · intro s hs X hX Y hY
    change H < ((G (X,Y)-G (X,Y)).card:ℝ)
    apply lt_of_not_ge
    intro hsmall
    have hXY : (X,Y) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨
      (mem_filter.mp hX).1,(mem_filter.mp hY).1⟩,hsmall⟩
    exact (mem_sdiff.mp hs).2 (mem_biUnion.mpr ⟨(X,Y),hXY,mem_inter.mpr ⟨
      mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hX⟩,mem_filter.mpr ⟨(mem_sdiff.mp hs).1,hY⟩⟩⟩)

end PSCC
