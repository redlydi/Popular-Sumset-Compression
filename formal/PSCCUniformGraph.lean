import PSCCGraphAsymptotic

namespace PSCC
open Finset Filter

/-- Uniform in the density: polynomial losses from the exceptional-graph
rows are absorbed by the available two logarithmic powers. -/
theorem graph_total_cost_uniform (B : ℕ) (D K : ℝ) (hD : 1 ≤ D) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ I δ : ℝ,
      1 ≤ I → 0 < δ → L^(-2/17:ℝ) ≤ δ → I ≤ K*δ⁻¹^2 →
      ∀ T E : ℕ, 1 ≤ T → Real.log T+1 ≤ D*L →
      (E:ℝ) ≤ Real.exp L/L^(2*B+14) →
      let P := L^B
      let k : ℕ := ⌈Real.exp (L/2)/L^(B+5)⌉₊
      let b : ℕ := ⌈8*I*D*L⌉₊
      let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
      let steps : ℕ := ⌈4*I*D*L⌉₊
      let pDiff : ℝ := min 1 ((k:ℝ)/(E+1))
      let pAnchor : ℝ := δ/(4*P)
      ((steps*(2*base + ⌈(Real.log T+1)/pAnchor⌉₊ *
        (k*b + ⌈(Real.log T+1)/pDiff⌉₊)) : ℕ) : ℝ) ≤ C*Real.exp (L/2) := by
  let B0 := 8*K*D+1
  let A0 := 4*D+1
  let D0 := 3*D+1
  let C0 := 16*K*B0+1
  let C1 := 2*C0+A0*(2*B0+D0)
  let C := (4*K*D+1)*C1
  have K0 : 0 < K := zero_lt_one.trans_le hK
  have d0 : 0 < D := zero_lt_one.trans_le hD
  have Bp : 0 < B0 := by dsimp [B0]; positivity
  have Ap : 0 < A0 := by dsimp [A0]; positivity
  have Dp : 0 < D0 := by dsimp [D0]; positivity
  have Cp : 0 < C0 := by dsimp [C0]; positivity
  have C1p : 0 < C1 := by dsimp [C1]; positivity
  have Cpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C,Cpos,?_⟩
  filter_upwards [graph_reduced_scale B] with L hL I δ hI hδ δlower Iupper T E hT hlog hE
  obtain ⟨hL,hr⟩ := hL
  let t := Real.sqrt L
  let r := Real.exp (L/2)/L^(B+5)
  let P := L^B
  have l0 : 0 < L := zero_lt_one.trans_le hL
  have hP : 1 ≤ P := one_le_pow₀ hL
  have t1 : 1 ≤ t := by simpa [t] using Real.sqrt_le_sqrt hL
  have t0 : 0 < t := zero_lt_one.trans_le t1
  have tt : t^2 = L := Real.sq_sqrt l0.le
  have invδ : δ⁻¹ ≤ L^(2/17:ℝ) := by
    have H := (inv_le_inv₀ hδ (Real.rpow_pos_of_pos l0 _)).mpr δlower
    rwa [show (-2/17:ℝ) = -(2/17) by norm_num,Real.rpow_neg l0.le,inv_inv] at H
  have invδt : δ⁻¹ ≤ t := by
    refine invδ.trans ?_
    dsimp [t]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have invδ2 : δ⁻¹^2 ≤ t := by
    refine (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) invδ 2).trans ?_
    rw [← Real.rpow_natCast,← Real.rpow_mul l0.le]
    dsimp [t]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have Iup : I ≤ K*t := Iupper.trans (mul_le_mul_of_nonneg_left invδ2 K0.le)
  have i0 : 0 < I := zero_lt_one.trans_le hI
  have bUp : 8*I*D+1 ≤ B0*t := by
    calc
      _ ≤ 8*(K*t)*D+t := by gcongr
      _ = _ := by dsimp [B0]; ring
  have aUp : 4*D/δ+1 ≤ A0*t := by
    rw [div_eq_mul_inv]
    calc
      _ ≤ 4*D*t+t := by gcongr
      _ = _ := by dsimp [A0]; ring
  have cUp : 16*I*(8*I*D+1)+1 ≤ C0*t^2 := by
    calc
      _ ≤ 16*(K*t)*(B0*t)+t^2 := by
        have h1 : (1:ℝ) ≤ t^2 := one_le_pow₀ t1
        gcongr
      _ = _ := by dsimp [C0]; ring
  have dUp : 3*D+1 ≤ D0*t := by
    simpa [D0] using mul_le_mul_of_nonneg_left t1 Dp.le
  have totUp : 2*(16*I*(8*I*D+1)+1) + (4*D/δ+1)*(2*(8*I*D+1)+(3*D+1))
        ≤ C1*t^2 := by
    calc
      _ ≤ 2*(C0*t^2)+(A0*t)*(2*(B0*t)+D0*t) := by gcongr
      _ = _ := by dsimp [C1]; ring
  have stUp : 4*I*D+1 ≤ (4*K*D+1)*t := by
    calc
      _ ≤ 4*(K*t)*D+t := by gcongr
      _ = _ := by ring
  obtain ⟨he,hs⟩ := graph_scale_powers B L hL
  let k : ℕ := ⌈r⌉₊
  let b : ℕ := ⌈8*I*D*L⌉₊
  let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
  let steps : ℕ := ⌈4*I*D*L⌉₊
  let pD : ℝ := min 1 ((k:ℝ)/(E+1))
  let pA : ℝ := δ/(4*P)
  let round : ℕ := 2*base + ⌈(Real.log T+1)/pA⌉₊*(k*b+⌈(Real.log T+1)/pD⌉₊)
  change ((steps*round:ℕ):ℝ) ≤ C*Real.exp (L/2)
  have hrnd := graph_round_cost_bound r L P I D δ hr hL hP hI hD hδ T E hT hlog (hE.trans he)
  change (round:ℝ) ≤ _ at hrnd
  change r*L*L*P = Real.exp (L/2)/L^3 at hs
  have rst : (round:ℝ) ≤ C1*t^2*(Real.exp (L/2)/L^3) := by
    rw [hs] at hrnd
    exact hrnd.trans (mul_le_mul_of_nonneg_right totUp (by positivity))
  have ste : (steps:ℝ) ≤ (4*K*D+1)*t*L := by
    have z := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*I*D*L)).le
    change (steps:ℝ) ≤ 4*I*D*L+1 at z
    calc
      _ ≤ _ := z
      _ ≤ (4*I*D+1)*L := by linarith only [hL]
      _ ≤ _ := mul_le_mul_of_nonneg_right stUp l0.le
  have t3 : t^3 ≤ L^2 := by
    rw [← tt,← pow_mul]
    exact pow_le_pow_right₀ t1 (by norm_num)
  rw [Nat.cast_mul]
  calc
    _ ≤ ((4*K*D+1)*t*L)*(C1*t^2*(Real.exp (L/2)/L^3)) := by gcongr
    _ = C*(t^3/L^2)*Real.exp (L/2) := by dsimp [C]; field_simp; ring
    _ ≤ _ := by
      have z : t^3/L^2 ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by simpa using t3)
      calc
        _ ≤ C*1*Real.exp (L/2) := by gcongr
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
theorem uniform_short_exceptional_graph_cover (B : ℕ) (K : ℝ) (hK : 1 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ I δ : ℝ, 1 ≤ I → 0 < δ → δ ≤ 1 → (Real.log (n:ℝ))^(-2/17:ℝ) ≤ δ →
      I ≤ K*δ⁻¹^2 → ∀ (A T E : Family) (m : ℤ),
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
  obtain ⟨C,hC,hcost⟩ := graph_total_cost_uniform B D K hD hK
  refine ⟨C,hC,?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually hcost, hlim.eventually (graph_reduced_scale B),
      eventually_ge_atTop (1:ℕ)] with n hco hscale hn I δ hI hδ hδ1 δlower Iupper A T E m hAn hm hmn hA hT heven hind hE hpop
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
    have hh := hco I δ hI hδ δlower Iupper T.card E.card (card_pos.mpr hTn) hLog Ebound
    have hcardR : ((V.card : ℝ) ≤ ((steps*(2*base + ⌈(Real.log T.card+1)/pA⌉₊ *
        (k*b + ⌈(Real.log T.card+1)/pD⌉₊)) : ℕ):ℝ)) := by exact_mod_cast hcard
    have hsqrt : Real.exp (L/2) = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
      congr 1
      dsimp [L]
      ring
    exact ⟨V,hV,hcardR.trans (hh.trans_eq (congrArg (C * ·) hsqrt)),hcover⟩
  · refine ⟨∅,empty_subset _,by simp [mul_nonneg hC.le (Real.sqrt_nonneg _)],?_⟩
    simp [Finset.not_nonempty_iff_eq_empty.mp hTn]

/-- Source exceptional independence threshold fits a fixed multiple of
    inverse-square density, uniformly down to the moving cutoff. -/
theorem uniform_exceptional_independence_calibration (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let I := (200000:ℝ)*δ⁻¹^2
    1 ≤ I ∧ (((δ/100)^2/16-(δ/100)^2/1000)⁻¹) ≤ I := by
  intro I
  have inv1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have ineq : (1:ℝ) ≤ δ⁻¹^2 := one_le_pow₀ inv1
  refine ⟨?_,?_⟩
  · dsimp [I]
    nlinarith only [ineq]
  · have eq : (δ/100)^2/16-(δ/100)^2/1000 = δ^2*((123:ℝ)/20000000) := by ring
    rw [eq, mul_inv, ← inv_pow]
    dsimp [I]
    rw [mul_comm (δ⁻¹^2)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end PSCC
