import PSCCUniformRadius
import PSCCIntegerLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PSCC

theorem uniform_spectral_rank_bound (L Delta D ell k : ℝ)
    (hL : Real.exp 1 ≤ L) (hD : 0 ≤ D)
    (hδ : L^(-2/17:ℝ) ≤ Delta) (hell : ell ≤ D*Real.log L)
    (hspan : let κ := (Delta/100)^2/1000
      k*(κ/2)^2/4 ≤ (2/κ)*ell+(κ/2)^2/4) :
    k ≤ (32*(10^7:ℝ)^3*D+1)*L^(12/17:ℝ)*Real.log L := by
  let e := Delta/100
  let κ := e^2/1000
  let c : ℝ := 10^7
  have L0 := (Real.exp_pos 1).trans_le hL
  have log1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le L0).mpr hL
  have L1 : 1 ≤ L := (Real.one_le_exp (by norm_num)).trans hL
  have ep : 0 < e := by dsimp [e]; exact div_pos ((Real.rpow_pos_of_pos L0 _).trans_le hδ) (by norm_num)
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  have he2 := pow_le_pow_left₀ (Real.rpow_nonneg L0.le (-2/17:ℝ)) hδ 2
  have hp : (L^(-2/17:ℝ))^2 = L^(-4/17:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul L0.le]; norm_num
  have hκ : L^(-4/17:ℝ)/c ≤ κ := by
    rw [hp] at he2
    dsimp [κ,e,c]
    rw [div_pow]
    linarith
  have hinv : κ⁻¹ ≤ c*L^(4/17:ℝ) := by
    have H := inv_le_inv₀ κ0 (by positivity : 0 < L^(-4/17:ℝ)/c)
    refine (H.mpr hκ).trans_eq ?_
    rw [inv_div,show (-4/17:ℝ)= -(4/17) by norm_num,Real.rpow_neg L0.le]
    field_simp [Real.rpow_pos_of_pos L0 (4/17:ℝ) |>.ne']
  have hmain : k ≤ 32*κ⁻¹^3*ell+1 := by
    change k*(κ/2)^2/4 ≤ (2/κ)*ell+(κ/2)^2/4 at hspan
    apply le_of_mul_le_mul_right _ (show 0 < (κ/2)^2/4 by positivity)
    calc
      _ = k*(κ/2)^2/4 := by ring
      _ ≤ _ := hspan
      _ = (32*κ⁻¹^3*ell+1)*((κ/2)^2/4) := by field_simp [κ0.ne']; ring
  have hpow : (L^(4/17:ℝ))^3 = L^(12/17:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul L0.le]; norm_num
  have hpow1 : 1 ≤ L^(12/17:ℝ) := by
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (0:ℝ) ≤ 12/17))
  have hprod : 1 ≤ L^(12/17:ℝ)*Real.log L := by
    simpa only [one_mul] using mul_le_mul hpow1 log1 (by norm_num) (by positivity)
  calc
    _ ≤ 32*κ⁻¹^3*ell+1 := hmain
    _ ≤ 32*κ⁻¹^3*(D*Real.log L)+1 := by gcongr
    _ ≤ 32*(c*L^(4/17:ℝ))^3*(D*Real.log L)+1 := by gcongr
    _ = 32*c^3*D*(L^(12/17:ℝ)*Real.log L)+1 := by rw [mul_pow,hpow]; ring
    _ ≤ _ := by dsimp [c]; nlinarith only [hprod]


open Filter
open scoped Topology

theorem uniform_localization_radii_eventually (b : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ (Delta N R : ℝ),
      (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 → n ≤ N → 0 < R →
      R ≤ 80*(Real.log n)^b →
      let e := Delta/100
      let κ := e^2/1000
      let j := ⌈Real.log n⌉₊
      ∀ k : ℕ, 0 < k → (k:ℝ)*(κ/2)^2/4 ≤ (2/κ)*Real.log R+(κ/2)^2/4 →
        let t := e/(1000*(k:ℝ))
        (k:ℝ)*Real.log (2/t) ≤ j*Real.log (1+e^2/2) ∧
        (k:ℝ)*Real.log (4/(t/j)) ≤ j*Real.log 2 ∧
        n^(99/100:ℝ) ≤ N*((t/j/(2*j))/2)^k := by
  let D : ℝ := 80+b
  let C : ℝ := 32*(10^7:ℝ)^3*D+1
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have hh := Real.tendsto_log_atTop.eventually (uniform_radius_exact_inputs_eventually C C0)
  have he := uniform_radius_size_eventually C 8 C0 (by norm_num)
  have hl := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1))
  filter_upwards [hh,he,hl] with n hh he hn Delta N R hδ hδ1 hnN r0 rle
  intro e κ j k hk hs t
  let L := Real.log n
  have L0 : 0 < L := (Real.exp_pos 1).trans_le hn
  have log1 : 1 ≤ Real.log L := (Real.le_log_iff_exp_le L0).mpr hn
  have hrlog : Real.log R ≤ D*Real.log L := by
    have H := Real.log_le_log r0 rle
    rw [Real.log_mul (by norm_num : (80:ℝ) ≠ 0) (pow_pos L0 _).ne',Real.log_pow] at H
    have h80 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<80)
    dsimp [D]
    nlinarith only [H,h80,log1]
  have hRank : (k:ℝ) ≤ C*L^(12/17:ℝ)*Real.log L :=
    uniform_spectral_rank_bound L Delta D (Real.log R) k hn D0 hδ hrlog hs
  obtain ⟨_,_,_,hp,hq,hr,hrl⟩ := hh k e hk (by dsimp [e]; linarith)
    (div_le_div_of_nonneg_right hδ (by norm_num)) hRank
  exact ⟨hp,hq,he k _ N hnN hr hRank hrl⟩


open Finset
open scoped Pointwise

theorem uniform_short_interval_localization (b : ℕ) :
    ∃ n₀ : ℝ, ∀ (A S : Family) (m : ℕ) (δ : ℝ), n₀ ≤ (A.card:ℝ) →
      let n : ℝ := A.card
      let L := Real.log n
      L^(-2/17:ℝ) ≤ δ → δ ≤ 1 →
      (m:ℝ) ≤ n*L^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
      (∀ s ∈ S, δ*n ≤ ((partners A s).card:ℝ)) →
      let τ := δ^2/64
      let e := δ/100
      let κ := e^2/1000
      ∃ (C T E E₁ E₂ Q W : Family),
        C ⊆ A ∧ T = S \ (E₁ ∪ E₂) ∧ E₁ ⊆ S ∧ E₂ ⊆ S ∧
        (E.card:ℝ) ≤ n/L^(2*b+14) ∧
        (∀ s ∈ S, ∀ t ∈ S, s-t ∈ E ↔ t-s ∈ E) ∧
        (∀ U ⊆ E₁, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
          (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
        (∀ U ⊆ E₂, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
          (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
        (∀ s ∈ T, δ*n/2 ≤ reps C A s) ∧
        ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ ∧
        ((Q+W).card:ℝ) ≤ 2*Q.card ∧
        n^(99/100:ℝ) ≤ Q.card ∧ n^(99/100:ℝ) ≤ W.card := by
  let B := 2*b+14
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (uniform_localization_radii_eventually (b+B))
  refine ⟨max (Real.exp 1) n₀,?_⟩
  intro A S m δ hn n L δlower δ1 short boundA boundS popular τ ε κ
  have np : 0 < n := (Real.exp_pos 1).trans_le ((le_max_left _ _).trans hn)
  have L1 : 1 ≤ L := (Real.le_log_iff_exp_le np).mpr ((le_max_left _ _).trans hn)
  have δ0 : 0 < δ := (Real.rpow_pos_of_pos (zero_lt_one.trans_le L1) _).trans_le δlower
  have n1 : 1 ≤ n := (Real.one_le_exp (by norm_num)).trans ((le_max_left _ _).trans hn)
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp np)
  let N := 20*(m+1)
  have mcard : A.card ≤ m+1 := by
    have H := card_le_card (show A ⊆ Icc (0:ℤ) m from fun a ha => mem_Icc.mpr (boundA a ha))
    simpa [Int.card_Icc] using H
  have nN : n ≤ N := by
    have H : A.card ≤ N := mcard.trans (by dsimp [N]; omega)
    exact Nat.cast_le.mpr H
  let j := ⌈L⌉₊
  let k₀ := ⌊n/(2*L^B)⌋₊
  have jL : L ≤ (j:ℝ) := Nat.le_ceil L
  have jp : 0 < j := Nat.cast_pos.mp ((show (0:ℝ) < L from by linarith only [L1]).trans_le jL)
  have d0 : 0 < 2*L^B := by positivity
  have klt : (k₀:ℝ) < N := by
    have h := Nat.floor_le (div_nonneg np.le d0.le)
    have H : n/(2*L^B) < n := (div_lt_iff₀ d0).mpr (by
      have hh := one_le_pow₀ L1 (n:=B)
      nlinarith only [mul_le_mul_of_nonneg_left hh np.le,np])
    exact (h.trans_lt H).trans_le nN
  have nmodel : (N:ℝ)/(k₀+1) ≤ 80*L^(b+B) := by
    have Nh : (N:ℝ) ≤ 40*n*L^b := by
      have H : 1 ≤ n*L^b := one_le_mul_of_one_le_of_one_le n1 (one_le_pow₀ L1)
      dsimp [N]
      push_cast
      linarith only [short,H]
    have kl : n/(2*L^B) ≤ (k₀:ℝ)+1 := (Nat.lt_floor_add_one _).le
    apply (div_le_iff₀ (by positivity : 0 < (k₀:ℝ)+1)).mpr
    have H := mul_le_mul_of_nonneg_left kl (by positivity : 0 ≤ 80*L^(b+B))
    refine Nh.trans ?_
    convert H using 1
    rw [pow_add]
    field_simp
    ring
  have rads := h₀ n ((le_max_right _ _).trans hn) δ N ((N:ℝ)/(k₀+1))
    δlower δ1 nN (by dsimp [N]; positivity) nmodel
  obtain ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,esize,even,bb₁,bb₂,pop,cd,td,dbl,qs,ws⟩ :=
    finite_integer_localization A S m k₀ j hA boundA boundS (Nat.cast_lt.mp klt) jp
      δ (n^(99/100:ℝ)) δ0 δ1 popular (fun k hk => rads k hk)
  refine ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,?_,(fun s hs t ht => even s t hs ht),
    bb₁,bb₂,pop,cd,td,dbl,qs,ws⟩
  have H := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg np.le d0.le)) (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(k₀:ℝ) := by exact_mod_cast esize
    _ ≤ 2*(n/(2*L^B)) := H
    _ = _ := by change 2*(n/(2*L^B))=n/L^B; ring

end PSCC

