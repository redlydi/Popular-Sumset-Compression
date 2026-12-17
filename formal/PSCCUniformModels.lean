import PSCCFixedAssembly
import PSCCUniformGlobal

namespace PSCC
open Finset Filter
open scoped Pointwise NNReal

set_option maxHeartbeats 1400000 in
/-- Uniform §4 model grouping with a single cutoff and an absolute interval exponent. -/
theorem section4_uniform_model_groups (a : ℕ)
    (params : ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → 1 < Real.log n*δ^9 →
      ∀ A : Family, A.card = n → A.Nonempty →
    ∃ (R : Family) (P : Finset Family) (K C b : ℚ≥0),
      R ⊆ A ∧ P.biUnion id ∪ R = A ∧ (↑P : Set Family).PairwiseDisjoint id ∧
      (P.card:ℝ) ≤ (Real.log n)^a ∧ differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 ∧
      0 < b ∧ (n:ℝ)/(Real.log n)^a ≤ (b:ℝ) ∧ (K:ℝ) ≤ (Real.log n)^a ∧
      (C:ℝ) ≤ (n:ℝ)*(Real.log n)^(9*a) ∧ (∀ X ∈ P, b ≤ (X.card:ℚ≥0)) ∧
      ∀ F : Family, ∃ L : Family → Family,
        ∀ s ∈ F, ∀ X ∈ activePieces A P s (δ/8),
          X.Nonempty ∧ ((X-X).card:ℚ≥0) ≤ K*X.card ∧
          F.filter (fun t => X ∈ activePieces A P t (δ/8)) ⊆ L X+(X-X) ∧
          ((L X).card:ℚ≥0)^2*(K^5*X.card) ≤ C)
    (cleanup : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 < Real.log n*δ^9 →
      ∀ (A S R : Family) (P : Finset Family), A.card = n →
      R ⊆ A → (P.card:ℝ) ≤ (Real.log n)^a →
      differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 →
      (∀ s ∈ S, δ*(n:ℝ) ≤ ((partners A s).card:ℝ)) →
      ∃ (B F W : Family), B ⊆ A ∧ W ⊆ F ∧ F ⊆ S ∧
        (B.card:ℝ) ≤ C*(δ^5)⁻¹*Real.sqrt n ∧
        (∀ s ∈ S\W, CoversSum B s) ∧
        (∀ s ∈ F, ((residualPartners A R s).card:ℝ) ≤ δ*n/8) ∧
        ∀ s ∈ W, ∀ X ∈ activePieces A P s (δ/8), ∀ Y ∈ activePieces A P s (δ/8),
          let SX := F.filter fun t => X ∈ activePieces A P t (δ/8)
          let SY := F.filter fun t => Y ∈ activePieces A P t (δ/8)
          (n:ℝ)/(Real.log n)^(4*a+12) < (((SX∩SY)-(SX∩SY)).card:ℝ)) : UniformSection4Models (196*a+96+1) := by
  classical
  let B0 := 196*a+96
  obtain ⟨C0,hC0,cleanup⟩ := cleanup
  refine ⟨C0,hC0,?_⟩
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logbig := loglim.eventually_ge_atTop (max 4 ((40*(2:ℝ)^B0)^9))
  filter_upwards [params,cleanup,logbig,eventually_ge_atTop (1:ℕ)]
    with n parts clean hlog hn δ A hδ hδ1 hAn hA density
  let L : ℝ := Real.log n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L4 : 4 ≤ L := (le_max_left _ _).trans hlog
  have L1 : 1 ≤ L := by linarith
  have hL : 0 < L := by linarith
  have den : 1 ≤ δ^9 * L := by rw [mul_comm]; exact density.le
  have Lbig0 := section4_uniform_log_threshold L δ L4 hδ den
  have Lbig1 := section4_uniform_absorption_threshold L δ B0 L1 hδ den
    ((le_max_right _ _).trans hlog)
  obtain ⟨R,P,K,C,b,hR,part,disj,pc,energy,hb,hbLow,kc,cc,pieces,nets⟩ := parts δ hδ density A hAn hA
  let S := ((A+A).filter (fun s => δ*(n:ℝ) ≤ (partners A s).card))
  have hsAll (s : ℤ) (hs : δ*(n:ℝ) ≤ (partners A s).card) : s ∈ S := by
    have hh := (mul_pos hδ hn0).trans_le hs
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_add.mpr ⟨x,hx1,s-x,hx2,by omega⟩,?_⟩
    exact hs
  obtain ⟨U0,F,W,sub0,hWF,hFS,c0,cov0,res,wide⟩ :=
    clean δ hδ hδ1.le density A S R P hAn hR pc energy (fun s hs => (mem_filter.mp hs).2)
  obtain ⟨T,ht⟩ := nets F
  let h : ℚ≥0 := (⌈(n:ℝ)/L^(4*a+12)⌉₊ : ℕ)
  have hLow : (n:ℝ)/L^(4*a+12) ≤ (h:ℝ) := by
    simpa [h] using Nat.le_ceil ((n:ℝ)/L^(4*a+12))
  have hh : 0 < h := by
    have hp : (0:ℝ) < h := (by positivity : 0 < (n:ℝ)/L^(4*a+12)).trans_le hLow
    exact_mod_cast hp
  have popW (s : ℤ) (hs : s ∈ W) : δ*(A.card:ℝ) ≤ (partners A s).card := by
    rw [hAn]
    exact (mem_filter.mp (hFS (hWF hs))).2
  obtain ⟨J,subJ,jc,pivot,cover,groups⟩ :=
    piece_survivor_groups_with_growth_original A R F W P hWF part disj hR hA δ hδ popW
      (fun s hs => by rw [hAn]; exact res s (hWF hs)) T K C h b hh hb pieces ht
      (by
        intro s hs x hx y hy
        have H := Nat.ceil_mono (wide s hs x hx y hy).le
        rw [Nat.ceil_natCast] at H
        apply Nat.cast_le.mpr H)
  refine ⟨U0,W,J,pivot,sub0,c0,?_,jc,cover,?_⟩
  · intro s hs hw
    exact cov0 s (mem_sdiff.mpr ⟨hsAll s hs,hw⟩)
  · intro p hp
    obtain ⟨_,hgroups⟩ := groups p hp
    let V := W.filter (fun s => pivot s = p)
    let Q := V.biUnion (fun s => activePieces A P s (δ/8))
    let U := Q.biUnion id
    obtain ⟨subU,Ulow,Upop,Z,hZ,budget⟩ := hgroups
    have ZP : Z ∈ P := (mem_filter.mp hZ).1
    have ZA : Z ⊆ A := by
      intro z hz
      rw [← part]
      exact mem_union_left _ (mem_biUnion.mpr ⟨Z,ZP,hz⟩)
    have zp : ((Z.card:ℝ)) ≤ n := by
      rw [← hAn]
      exact_mod_cast card_le_card ZA
    have zl : (n:ℝ)/L^a ≤ (Z.card:ℝ) := hbLow.trans (by exact_mod_cast pieces Z ZP)
    have QP : Q ⊆ P := by
      intro X hX
      obtain ⟨s,hs,hX⟩ := mem_biUnion.mp hX
      exact (mem_filter.mp hX).1
    have qp : (Q.card:ℝ) ≤ L^a := (Nat.cast_le.mpr (card_le_card QP)).trans pc
    have numer := section4_group_model_log_power n L C h b Z.card Q.card K a hn0 L1
      (by positivity) (by positivity) (by positivity) cc hLow hbLow zl zp qp kc
    have Unorm : (((U+U)-(U+U)).card:ℝ) ≤ (n:ℝ)*L^B0 := by
      have bb : (((((2:ℕ) • U - (2:ℕ) • U).card):ℝ)) ≤
          ((Q.card:ℝ)*(((C^2/h)^2/b)/Z.card))^4*((K:ℝ)^8*Z.card) := by
        exact_mod_cast budget
      rw [two_nsmul] at bb
      exact bb.trans numer
    have Ulow' : (δ/2)*(n:ℝ) ≤ (U.card:ℝ) := by rw [hAn] at Ulow; linarith only [Ulow]
    have hhalf := section4_log_size_comparison n U.card δ hn0 hδ Ulow' Lbig0
    have hlU : (20/δ)*(2:ℝ)^B0 ≤ Real.log U.card := Lbig1.trans hhalf
    refine ⟨U,subU,Ulow',?_,?_⟩
    · intro s hs he
      have hpop := Upop s (mem_filter.mpr ⟨hs,he⟩)
      rw [hAn] at hpop
      exact (by ring : (δ/2)*(n:ℝ) = δ*n/2).le.trans hpop
    · exact section4_absorb_model_constant n U.card δ _ B0 hn0 hδ hL.le Ulow' hhalf Unorm hlU

end PSCC
