import PSCCGraphRound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PSCCGraphCost
import Mathlib.Tactic.FieldSimp

namespace PSCC
open Finset Filter

theorem graph_short_target_log (B : ℕ) (n L : ℝ) (m : ℤ)
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hln : Real.log n = L) (hm : 0 ≤ m)
    (hmn : (m:ℝ) ≤ n*L^B) (T : Finset ℤ) (hT : T.Nonempty)
    (hT' : ∀ s ∈ T, 0 ≤ s ∧ s ≤ 2*m) :
    Real.log T.card+1 ≤ ((B:ℝ)+4)*L := by
  have hc : T.card ≤ (Icc 0 (2*m)).card :=
    card_le_card (fun s hs => mem_Icc.mpr (hT' s hs))
  rw [Int.card_Icc] at hc
  have hc' : (T.card : ℤ) ≤ 2*m+1 := by
    exact (Int.ofNat_le.mpr hc).trans (by rw [Int.toNat_of_nonneg (by omega)]; omega)
  have hcR : (T.card:ℝ) ≤ (2*m+1:ℤ) := by exact_mod_cast hc'
  have hcR' : (T.card:ℝ) ≤ 3*(n*L^B) := by
    have hu : 1 ≤ L^B := one_le_pow₀ hL
    have hh := mul_le_mul hn hu (by positivity : 0 ≤ (1:ℝ)) (by linarith : 0 ≤ n)
    push_cast at hcR
    linarith only [hcR,hmn,hh]
  have hpos : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
  have hpL : 0 < L := by linarith
  have hpn : 0 < n := by linarith
  have h := Real.log_le_log hpos hcR'
  rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by positivity : n*L^B ≠ 0),
    Real.log_mul hpn.ne' (by positivity : L^B ≠ 0), hln, Real.log_pow] at h
  have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_self hpL.le) (show (0:ℝ) ≤ B by positivity)
  nlinarith only [h,h3,hb,hL]

theorem graph_short_anchor_density (B : ℕ) (n L δ : ℝ) (m : ℤ)
    (hL : 1 ≤ L) (hn : 1 ≤ n) (hδ : 0 < δ) (hm : 0 ≤ m)
    (hmn : (m:ℝ) ≤ n*L^B) :
    δ/(4*L^B) * ((Icc (-m) (2*m)).card : ℝ) ≤ δ*n := by
  have hcp : ((Icc (-m) (2*m)).card : ℤ) = 3*m+1 := by
    rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    omega
  have hcp' : ((Icc (-m) (2*m)).card : ℝ) = ((3*m+1:ℤ):ℝ) := by exact_mod_cast hcp
  have hu : 1 ≤ L^B := one_le_pow₀ hL
  have hh := mul_le_mul hn hu (by positivity : 0 ≤ (1:ℝ)) (by linarith : 0 ≤ n)
  have hbound : ((Icc (-m) (2*m)).card : ℝ) ≤ 4*(n*L^B) := by
    push_cast at hcp'
    linarith only [hcp',hmn,hh]
  have hp : 0 < 4*L^B := by
    have hLp : 0 < L := by linarith
    positivity
  calc
    _ ≤ δ/(4*L^B)*(4*(n*L^B)) := mul_le_mul_of_nonneg_left hbound (div_nonneg hδ.le hp.le)
    _ = _ := by
      field_simp [show L ≠ 0 by linarith];
      ring

end PSCC


namespace PSCC
open Finset Filter

set_option maxHeartbeats 1000000 in
theorem short_exceptional_graph_cover (B : ℕ) (I δ : ℝ)
    (hI : 1 ≤ I) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A T E : Family) (m : ℤ),
      A.card = n → 0 ≤ m → (m:ℝ) ≤ (n:ℝ)*(Real.log n)^B →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ m) →
      (∀ s ∈ T, 0 ≤ s ∧ s ≤ 2*m) →
      (∀ s ∈ T, ∀ t ∈ T, s-t ∈ E ↔ t-s ∈ E) →
      (∀ U ⊆ T, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) → (U.card:ℝ) ≤ I) →
      (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^(2*B+14) →
      (∀ s ∈ T, δ*(n:ℝ) ≤ ((partners A s).card:ℝ)) →
      ∃ V ⊆ A, ((V.card : ℝ) ≤ C*Real.sqrt n) ∧ ∀ s ∈ T, CoversSum V s := by
  let D : ℝ := B+4
  have hD : 1 ≤ D := by dsimp [D]; linarith [show (0:ℝ) ≤ B by positivity]
  obtain ⟨C,hC,hcost⟩ := graph_total_cost_asymptotic B I D δ hI hD hδ
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually hcost, hlim.eventually (graph_reduced_scale B),
      eventually_ge_atTop (1:ℕ)] with n hco hscale hn A T E m hAn hm hmn hA hT heven hind hE hpop
  let L : ℝ := Real.log n
  let P := L^B
  let r := Real.exp (L/2)/L^(B+5)
  let k : ℕ := ⌈r⌉₊
  let b : ℕ := ⌈8*I*D*L⌉₊
  let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
  let steps : ℕ := ⌈4*I*D*L⌉₊
  let pD : ℝ := min 1 ((k:ℝ)/(E.card+1))
  let pA : ℝ := δ/(4*P)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  obtain ⟨hL,hr⟩ := hscale
  change 1 ≤ L at hL
  change 1 ≤ r at hr
  have hl : 0 < L := by linarith
  have hP : 1 ≤ P := one_le_pow₀ hL
  have hp : 0 < P := by linarith
  have hi : 0 < I := by linarith
  have hd : 0 < D := by linarith
  have hk : (1:ℝ) ≤ k := hr.trans (Nat.le_ceil _)
  have hkp : 0 < k := Nat.cast_pos.mp (by linarith : 0 < (k:ℝ))
  have hb : (1:ℝ) ≤ b := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hID : (1:ℝ) ≤ I*D := one_le_mul_of_one_le_of_one_le hI hD
    have hIDL := one_le_mul_of_one_le_of_one_le hID hL
    nlinarith only [hIDL]
  have hbp : 0 < b := Nat.cast_pos.mp (by linarith : 0 < (b:ℝ))
  have hbdiag : 8*I*((k*b:ℕ):ℝ) ≤ (base:ℝ) := Nat.le_ceil _
  have hbI : 2*I ≤ (base:ℝ) := by
    have hh := one_le_mul_of_one_le_of_one_le hk hb
    push_cast at hbdiag
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 8*I by positivity)
    linarith only [hbdiag,he,hi]
  have hbRows : ((k*b:ℕ):ℝ) ≤ (base:ℝ)/(8*I) := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [mul_comm] using hbdiag
  have hpDp : 0 < pD := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hpD1 : pD ≤ 1 := min_le_left _ _
  have hpAp : 0 < pA := div_pos hδ (by positivity)
  have hpA1 : pA ≤ 1 := by
    dsimp [pA]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hdensity : pD*E.card ≤ (k:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left (show 0 ≤ (E.card:ℝ) by positivity) hpDp.le
    have hpDE : pD*((E.card:ℝ)+1) ≤ (k:ℝ) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hpDE,hpDp]
  by_cases hTn : T.Nonempty
  · have hLog : Real.log T.card+1 ≤ D*L :=
      graph_short_target_log B n L m hL hnR rfl hm hmn T hTn hT
    have hRow : ⌈(Real.log T.card+1)/(1/(8*I))⌉₊ ≤ b := by
      apply Nat.ceil_mono
      rw [div_div_eq_mul_div, div_one]
      calc
        _ ≤ (D*L)*(8*I) := mul_le_mul_of_nonneg_right hLog (by positivity)
        _ = _ := by ring
    have hanchor (s : ℤ) (hs : s ∈ T) :
        pA*((Icc (-m) (2*m)).card:ℕ) ≤ ((partners A s).card:ℝ) :=
      (graph_short_anchor_density B n L δ m hL hnR hδ hm hmn).trans (hpop s hs)
    have hrounds : (1-1/(4*I))^steps*T.card < 1 := by
      simpa only [steps, mul_assoc] using graph_num_rounds I (D*L) T.card hI
        (card_pos.mpr hTn) hLog
    obtain ⟨V,hV,hcard,hcover⟩ :=
      graph_exceptional_cover_finite A T E m hA hT heven hm I hI hind
        k b base steps hkp hbp hbI hbRows pD pA hpDp hpD1 hpAp hpA1 hdensity hanchor hRow hrounds
    have hExp : Real.exp L = (n:ℝ) := Real.exp_log hn0
    have Ebound : (E.card:ℝ) ≤ Real.exp L/L^(2*B+14) := by simpa only [hExp] using hE
    have hh := hco T.card E.card (card_pos.mpr hTn) hLog Ebound
    have hcardR : ((V.card : ℝ) ≤ ((steps*(2*base + ⌈(Real.log T.card+1)/pA⌉₊ *
        (k*b + ⌈(Real.log T.card+1)/pD⌉₊)) : ℕ):ℝ)) := by exact_mod_cast hcard
    have hsqrt : Real.exp (L/2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
      congr 1
      dsimp [L]
      ring
    have hLe : Real.exp (L/2) / L^2 ≤ Real.sqrt n := by
      rw [← hsqrt]
      exact div_le_self (Real.exp_pos _).le (one_le_pow₀ hL)
    refine ⟨V,hV,hcardR.trans (hh.trans (mul_le_mul_of_nonneg_left hLe hC.le)), hcover⟩
  · refine ⟨∅,empty_subset _,by simp [mul_nonneg hC.le (Real.sqrt_nonneg _)],?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hTn]

end PSCC

