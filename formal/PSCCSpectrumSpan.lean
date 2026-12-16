import PSCCCharacterMoment
import PSCCDiscreteFourier

namespace PSCC
open Finset

/-- Aggregate generator sets from all peeled chunks without counting
    common frequencies more than once. -/
theorem signedSpan_chunk_union {G : Type*} [AddCommGroup G] [DecidableEq G]
    (chunks : List (Finset G)) (c D : ℝ) (hc : 0 ≤ c)
    (H : ∀ F ∈ chunks, ∃ L : Finset G, (L.card:ℝ)*c ≤ D ∧
      ∀ a ∈ F, ∃ T U, T ⊆ L ∧ U ⊆ L ∧ Disjoint T U ∧
        a = (∑ x ∈ T, x) - ∑ x ∈ U, x) :
    ∃ Γ : Finset G, (Γ.card:ℝ)*c ≤ (chunks.length:ℝ)*D ∧
      ∀ F ∈ chunks, ∀ a ∈ F, ∃ T U, T ⊆ Γ ∧ U ⊆ Γ ∧ Disjoint T U ∧
        a = (∑ x ∈ T, x) - ∑ x ∈ U, x := by
  induction chunks with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons F tail ih =>
    obtain ⟨L,hL,hSpan⟩ := H F (by simp)
    obtain ⟨Γ,hΓ,hTail⟩ := ih (fun U hU => H U (List.mem_cons_of_mem _ hU))
    refine ⟨L∪Γ, ?_, ?_⟩
    · have hcard : ((L∪Γ).card:ℝ) ≤ L.card + Γ.card := by
        exact_mod_cast card_union_le L Γ
      have hh := mul_le_mul_of_nonneg_right hcard hc
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith only [hh,hL,hΓ]
    · intro U hU a ha
      rcases List.mem_cons.mp hU with rfl | hu
      · obtain ⟨T,V,hT,hV,hD,he⟩ := hSpan a ha
        exact ⟨T,V,hT.trans (subset_union_left),hV.trans (subset_union_left),hD,he⟩
      · obtain ⟨T,V,hT,hV,hD,he⟩ := hTail U hu a ha
        exact ⟨T,V,hT.trans (subset_union_right),hV.trans (subset_union_right),hD,he⟩

/-- Real cyclic residual with the manuscript's signed-span witness for
    every removed frequency, with the dimension budget before replacing
    parameters by their asymptotic values. -/
theorem cyclic_spectral_span {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (n κ : ℝ) (hn : 0 < n) (hk : 0 < κ) (hk1 : κ ≤ 2) (m : ℕ) (hm : m < N)
    (energy : (∑ x,f x^2) = n) :
    let c := cyclicCoeffs (fun x => (f x:ℂ))
    ∃ (R E Γ : Finset (ZMod N)),
      (1 : ZMod N) ∈ Γ ∧ E.card ≤ 2*m ∧ (∀ a ∈ R, -a ∈ R) ∧
      (Γ.card:ℝ)*(κ/2)^2/4 ≤ (2/κ)*Real.log ((N:ℝ)/(m+1)) + (κ/2)^2/4 ∧
      (∀ a ∉ R, ∃ T U, T ⊆ Γ ∧ U ⊆ Γ ∧ Disjoint T U ∧
        a = (∑ x ∈ T, x) - ∑ x ∈ U, x) ∧
      ∀ d ∉ E,
        let r := cyclicSynthesis (fun a => if a ∈ R then c a else 0)
        |∑ x, (r x).re*(r (x-d)).re| ≤ κ*n := by
  classical
  intro c
  obtain ⟨R,E,chunks,Ec,Rs,lc,cover,cert,rem⟩ :=
    cyclic_spectral_residual f n κ hn hk m energy
  let t := κ/2
  let b := t^2/4
  let D := Real.log ((N:ℝ)/(m+1))
  have b0 : 0 ≤ b := by unfold b; positivity
  have D0 : 0 ≤ D := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity : 0 < (m:ℝ)+1)).mpr
    have H : ((m+1:ℕ):ℝ) ≤ N := Nat.cast_le.mpr hm
    simpa using H
  obtain ⟨Γ,Γbound,Γspan⟩ := signedSpan_chunk_union chunks b D b0 (by
    intro F hF
    obtain ⟨U,hu,hc⟩ := cert F hF
    have Upos : 0 < U.card := by omega
    obtain ⟨L,_,_,rank,span⟩ :=
      zmod_large_spectrum_span U (card_pos.mp Upos) t (by unfold t; positivity) (by unfold t; linarith)
    refine ⟨L, ?_, fun a ha => span a (mem_filter.mpr ⟨mem_univ _,hc a ha⟩)⟩
    have rank' : (L.card:ℝ)*b ≤ Real.log ((N:ℝ)/U.card) := by
      simpa [b,mul_div_assoc,ZMod.card] using rank
    refine rank'.trans (Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega : 0 < N)) (Nat.cast_pos.mpr Upos)) ?_)
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity : 0 < (m:ℝ)+1)
    exact_mod_cast hu)
  let Γ' := insert 1 Γ
  refine ⟨R,E,Γ',mem_insert_self _ _,Ec,Rs,?_,?_,rem⟩
  · have card : (Γ'.card:ℝ) ≤ Γ.card+1 := by exact_mod_cast card_insert_le 1 Γ
    have h := mul_le_mul_of_nonneg_right card b0
    have h' := mul_le_mul_of_nonneg_right lc D0
    change (Γ'.card:ℝ)*t^2/4 ≤ (2/κ)*D + b
    simpa [b,mul_div_assoc] using (show (Γ'.card:ℝ)*b ≤ (2/κ)*D+b by linarith only [h,h',Γbound])
  · intro a ha
    obtain ⟨F,hF,haF⟩ := cover a ha
    obtain ⟨T,U,hT,hU,hD,he⟩ := Γspan F hF a haF
    exact ⟨T,U,hT.trans (subset_insert _ _),hU.trans (subset_insert _ _),hD,he⟩

end PSCC
