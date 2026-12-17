import PSCCSection4Cleanup
import PSCCPivotGrowthOriginal
import PSCCSection4Budget
import PSCCPivotLift
import PSCCSection5
import PSCCPieceParameters

namespace PSCC
open Finset Filter
open scoped Pointwise NNReal

/-- Precisely the eventual §4 peeling-and-translation parameter package
needed by the fixed-threshold assembly. -/
def Section4PieceParameters (a : ℕ) (δ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Family, A.card = n → A.Nonempty →
    ∃ (R : Family) (P : Finset Family) (K C b : ℚ≥0),
      R ⊆ A ∧ P.biUnion id ∪ R = A ∧ (↑P : Set Family).PairwiseDisjoint id ∧
      (P.card:ℝ) ≤ (Real.log n)^a ∧ differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 ∧
      0 < b ∧ (n:ℝ)/(Real.log n)^a ≤ (b:ℝ) ∧ (K:ℝ) ≤ (Real.log n)^a ∧
      (C:ℝ) ≤ (n:ℝ)*(Real.log n)^(9*a) ∧ (∀ X ∈ P, b ≤ (X.card:ℚ≥0)) ∧
      ∀ F : Family, ∃ L : Family → Family,
        ∀ s ∈ F, ∀ X ∈ activePieces A P s (δ/8),
          X.Nonempty ∧ ((X-X).card:ℚ≥0) ≤ K*X.card ∧
          F.filter (fun t => X ∈ activePieces A P t (δ/8)) ⊆ L X+(X-X) ∧
          ((L X).card:ℚ≥0)^2*(K^5*X.card) ≤ C

set_option maxHeartbeats 1400000 in
/-- Fixed-density §4 assembly: cleanup, pivot groups, numeric length
budget, short Freiman-type model lift, and union with both repairs. -/
theorem section4_eventual_cover_of_parameters (a : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (localCover : LocalCover) (params : Section4PieceParameters a δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ A : Family, A.card = n → A.Nonempty →
      ∃ V ⊆ A, ((V.card:ℝ) ≤ C*Real.sqrt n) ∧ Covers A V δ := by
  classical
  let B0 := 196*a+96
  let B := B0+1
  obtain ⟨C0,hC0,cleanup⟩ := section4_cleanup a δ hδ hδ1
  obtain ⟨C1,hC1,lift⟩ := pivot_models_cover B δ hδ
    (short_interval_cover_of_local B (δ/16) (by linarith) (by linarith) localCover)
  refine ⟨C0+C1,by positivity,?_⟩
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logbig := loglim.eventually_ge_atTop (max 1 (max (-2*Real.log (δ/2)) (2*((20/δ)*(2:ℝ)^B0))))
  filter_upwards [params,cleanup,logbig,eventually_ge_atTop (1:ℕ)] with n parts clean hlog hn A hAn hA
  let L : ℝ := Real.log n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have L1 : 1 ≤ L := (le_max_left _ _).trans hlog
  have hL : 0 < L := by linarith
  have Lbig0 : -2*Real.log (δ/2) ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hlog)
  have Lbig1 : 2*((20/δ)*(2:ℝ)^B0) ≤ L :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlog)
  obtain ⟨R,P,K,C,b,hR,part,disj,pc,energy,hb,hbLow,kc,cc,pieces,nets⟩ := parts A hAn hA
  let S := ((A+A).filter (fun s => δ*(n:ℝ) ≤ (partners A s).card))
  have hsAll (s : ℤ) (hs : δ*(A.card:ℝ) ≤ (partners A s).card) : s ∈ S := by
    have hh := (mul_pos hδ (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le hs
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_add.mpr ⟨x,hx1,s-x,hx2,by omega⟩,?_⟩
    rwa [hAn] at hs
  obtain ⟨U0,F,W,sub0,hWF,hFS,c0,cov0,res,wide⟩ :=
    clean A S R P hAn hR pc energy (fun s hs => (mem_filter.mp hs).2)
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
  obtain ⟨U1,sub1,c1,cov1⟩ := lift A W J pivot jc cover (by
    intro p hp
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
    have Upos : (0:ℝ) < U.card := (mul_pos (by positivity : 0 < δ/2) hn0).trans_le Ulow'
    have hhalf := section4_log_size_comparison n U.card δ hn0 hδ Ulow' Lbig0
    have hlU : (20/δ)*(2:ℝ)^B0 ≤ Real.log U.card := by
      linarith only [Lbig1,hhalf]
    refine ⟨U,subU,card_pos.mp (Nat.cast_pos.mp Upos),?_,?_⟩
    · exact fun s hs he => Upop s (mem_filter.mpr ⟨hs,he⟩)
    · exact section4_absorb_model_constant n U.card δ _ B0 hn0 hδ hL.le Ulow' hhalf Unorm hlU)
  refine ⟨U0∪U1,union_subset sub0 sub1,?_,?_⟩
  · have hc : ((U0∪U1).card:ℝ) ≤ (U0.card:ℝ)+U1.card := by exact_mod_cast card_union_le U0 U1
    rw [hAn] at c1
    linarith only [hc,c0,c1]
  · intro s hs
    have h := hsAll s hs
    by_cases hw : s ∈ W
    · exact coversSum_of_subset subset_union_right (cov1 s hw)
    · exact coversSum_of_subset subset_union_left (cov0 s (mem_sdiff.mpr ⟨h,hw⟩))

end PSCC


namespace PSCC
open Filter Finset

/-- Turn the eventual fixed-density proof into the exact theorem, absorbing
the bounded initial range by taking the whole set. -/
theorem fixed_threshold_of_local_and_piece_parameters (localCover : LocalCover)
    (params : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ a : ℕ, Section4PieceParameters a δ) :
    FixedThreshold := by
  intro δ hδ hδ1
  obtain ⟨a,ha⟩ := params δ hδ hδ1
  obtain ⟨C,hC,h⟩ := section4_eventual_cover_of_parameters a δ hδ hδ1.le localCover ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨C+(N:ℝ),by positivity,?_⟩
  intro A hA
  by_cases hh : N ≤ A.card
  · obtain ⟨V,hV,cV,covers⟩ := hN A.card hh A rfl hA
    exact ⟨V,hV,cV.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg N))
      (Real.sqrt_nonneg _)),covers⟩
  · have hsmall : (A.card:ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge hh).le
    have ha1 : (1:ℝ) ≤ A.card := by exact_mod_cast (card_pos.mpr hA : 1 ≤ A.card)
    have hsq : 1 ≤ Real.sqrt A.card := by simpa using Real.sqrt_le_sqrt ha1
    have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (N:ℝ) by positivity)
    refine ⟨A,Subset.rfl,?_,?_⟩
    · calc
        _ ≤ (N:ℝ) := hsmall
        _ ≤ (N:ℝ)*Real.sqrt A.card := by simpa only [mul_one] using hmul
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    · intro s hs
      have hh := (mul_pos hδ (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le hs
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      exact ⟨x,hx1,s-x,hx2,by omega⟩

end PSCC


namespace PSCC
open Finset Filter
open scoped NNReal Pointwise

set_option maxHeartbeats 1500000 in
theorem section4_piece_parameters_400 (δ : ℝ) (hδ : 0 < δ) :
    Section4PieceParameters 400 δ := by
  classical
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logbig := loglim.eventually_ge_atTop (max 2 (8/δ))
  filter_upwards [logbig,eventually_ge_atTop (1:ℕ)] with n ev hn A hAn hA
  let L : ℝ := Real.log n
  let α : ℝ := 1/(2*L^8)
  have L2 : 2 ≤ L := (le_max_left _ _).trans ev
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLpow (k : ℕ) (hk : 0 < k) : 2 ≤ L^k := by
    refine L2.trans ?_
    simpa only [pow_one] using (pow_le_pow_right₀ L1 hk : L^1 ≤ L^k)
  have Lbig : 8/δ ≤ L^200 := ((le_max_right _ _).trans ev).trans (by
    simpa only [pow_one] using (pow_le_pow_right₀ L1 (by norm_num) : L^1 ≤ L^200))
  obtain ⟨P,R,disj,disjR,part,pieces,energy,pcount⟩ :=
    energy_greedy_partition A A hA Subset.rfl α (by dsimp [α]; positivity)
  have hR : R ⊆ A := by intro x hx; rw [← part]; exact mem_union_right _ hx
  have hPA (X : Family) (hx : X ∈ P) : X ⊆ A := by
    intro x h
    rw [← part]
    exact mem_union_left _ (mem_biUnion.mpr ⟨X,hx,h⟩)
  have e : differenceEnergy R ≤ (n:ℝ)^3/L^8 := by
    rw [hAn] at energy
    refine energy.trans_eq ?_
    dsimp [α]
    ring
  obtain ⟨pc,_,_,_,own⟩ := section4_piece_parameters A (∅ : Family) P hA L δ L2 hδ Lbig
    pcount hPA pieces
  let K : ℚ≥0 := (⌈L^200⌉₊ : ℕ)
  let C : ℚ≥0 := (⌈(n:ℝ)*L^(7*400)⌉₊ : ℕ)
  let b : ℚ≥0 := (⌈(n:ℝ)/L^400⌉₊ : ℕ)
  have hp200 : L^200 ≤ L^400 := pow_le_pow_right₀ L1 (by norm_num)
  have Klo : L^200 ≤ (K:ℝ) := by simpa [K] using Nat.le_ceil (L^200)
  have Khi : (K:ℝ) ≤ L^400 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ L^200 by positivity)
    have h2 := hLpow 200 (by norm_num)
    have heq : L^400 = L^200*L^200 := by rw [show (400:ℕ) = 200+200 by norm_num,pow_add]
    rw [heq]
    change ((⌈L^200⌉₊:ℕ):ℝ) ≤ _
    nlinarith only [hh,h2,sq_nonneg (L^200-2)]
  have Clo : (n:ℝ)*L^(7*400) ≤ (C:ℝ) := by simpa [C] using Nat.le_ceil ((n:ℝ)*L^(7*400))
  have Chi : (C:ℝ) ≤ (n:ℝ)*L^(9*400) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*L^(7*400) by positivity)
    have ha := one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ L1 (n := 7*400))
    have hb := mul_le_mul_of_nonneg_right (hLpow (2*400) (by norm_num))
      (show 0 ≤ (n:ℝ)*L^(7*400) by positivity)
    have heq : (n:ℝ)*L^(9*400) = L^(2*400)*((n:ℝ)*L^(7*400)) := by
      rw [show (9*400:ℕ) = 2*400+7*400 by norm_num,pow_add]; ring
    rw [heq]
    change ((⌈(n:ℝ)*L^(7*400)⌉₊:ℕ):ℝ) ≤ _
    nlinarith only [hh,ha,hb]
  have blo : (n:ℝ)/L^400 ≤ (b:ℝ) := by simpa [b] using Nat.le_ceil ((n:ℝ)/L^400)
  have bpos : 0 < b := by
    have hh : (0:ℝ) < b := (by positivity : 0 < (n:ℝ)/L^400).trans_le blo
    exact_mod_cast hh
  have bsmall (X : Family) (hX : X ∈ P) : b ≤ (X.card:ℚ≥0) := by
    have H := (own X hX).2.1
    rw [hAn] at H
    have hh := (div_le_div_of_nonneg_left hnp.le (by positivity : 0 < L^200) hp200).trans H
    have hh' := Nat.ceil_mono hh
    rw [Nat.ceil_natCast] at hh'
    exact Nat.cast_le.mpr hh'
  refine ⟨R,P,K,C,b,hR,part,disj,pc.trans hp200,e,bpos,blo,Khi,Chi,bsmall,?_⟩
  intro F
  obtain ⟨_,K',T,kc,hh⟩ := section4_piece_parameters A F P hA L δ L2 hδ Lbig pcount hPA pieces
  have hK' : K' ≤ K := by
    exact_mod_cast kc.trans Klo
  refine ⟨T,?_⟩
  intro s hs X hX
  have XP : X ∈ P := (mem_filter.mp hX).1
  obtain ⟨hne,size,diff,cover,count⟩ := hh X XP
  refine ⟨hne,diff.trans (mul_le_mul_right' hK' _),cover,?_⟩
  have hp : (X.card:ℝ) ≤ n := by rw [← hAn]; exact_mod_cast card_le_card (hPA X XP)
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) count 2
  have h2 := pow_le_pow_left₀ (NNRat.cast_nonneg K) Khi 5
  have h3 := mul_le_mul h2 hp (Nat.cast_nonneg _) (by positivity : 0 ≤ (L^400)^5)
  have h4 := mul_le_mul h1 h3 (by positivity : 0 ≤ (K:ℝ)^5*(X.card:ℝ))
    (by positivity : 0 ≤ (L^400)^2)
  have hf : (L^400)^2 * ((L^400)^5 * (n:ℝ)) = (n:ℝ)*L^(7*400) := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    ring
  exact_mod_cast (h4.trans (hf.le.trans Clo))

theorem fixed_threshold_of_local_cover (localCover : LocalCover) : FixedThreshold := by
  apply fixed_threshold_of_local_and_piece_parameters localCover
  intro δ hδ _
  exact ⟨400, section4_piece_parameters_400 δ hδ⟩

end PSCC

