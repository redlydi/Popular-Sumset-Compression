import PSCCSparseSection4

namespace PSCC
open Finset Filter
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem sparse_repair_balanced_numeric (rho r L : ℝ) (F E : ℕ)
    (hρ : 0 < rho) (hρ1 : rho ≤ 1) (hr : 1 ≤ rho*r) (hL : 1 ≤ L)
    (hF : 0 < F) (hLog : Real.log F+1 ≤ 3*L) (hE : (E:ℝ) ≤ r^2) :
    let I := 1/rho^2
    let k := ⌈rho*r⌉₊
    let b := ⌈24*I*L⌉₊
    let base := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
    let steps := ⌈12*I*L⌉₊
    let pD := min 1 ((k:ℝ)/(E+1))
    ((steps*(2*base + ⌈(Real.log F+1)/(rho^2/2)⌉₊ *
        (k*b+⌈(Real.log F+1)/pD⌉₊)) : ℕ):ℝ) ≤ 16000*(rho⁻¹)^5*r*L^3 := by
  intro I k b base steps pD
  have I1 : 1 ≤ I := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have I0 : 0 < I := by linarith
  have L0 : 0 < L := by linarith
  have rr : 0 < r := pos_of_mul_pos_left (by rw [mul_comm]; exact zero_lt_one.trans_le hr) hρ.le
  have r1 : 1 ≤ r := hr.trans ((mul_le_mul_of_nonneg_right hρ1 rr.le).trans_eq (one_mul _))
  have IL : 1 ≤ I*L := one_le_mul_of_one_le_of_one_le I1 hL
  have IrL : 1 ≤ I^2*(rho*r)*L :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ I1) hr) hL
  have hk1 : 1 ≤ (k:ℝ) := hr.trans (Nat.le_ceil _)
  have k0 : 0 < (k:ℝ) := by linarith
  have hk : (k:ℝ) ≤ 2*(rho*r) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ rho*r by positivity)
    change (k:ℝ) < rho*r+1 at hh
    linarith
  have hb : (b:ℝ) ≤ 25*(I*L) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 24*I*L by positivity)
    change (b:ℝ) < 24*I*L+1 at hh
    linarith
  have hsteps : (steps:ℝ) ≤ 13*(I*L) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 12*I*L by positivity)
    change (steps:ℝ) < 12*I*L+1 at hh
    linarith
  have hkb : ((k*b:ℕ):ℝ) ≤ 50*I*(rho*r)*L := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (2*(rho*r))*(25*(I*L)) := mul_le_mul hk hb (by positivity) (by positivity)
      _ = _ := by ring
  have hbase : (base:ℝ) ≤ 401*I^2*(rho*r)*L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 8*I*((k*b:ℕ):ℝ) by positivity)
    change (base:ℝ) < 8*I*((k*b:ℕ):ℝ)+1 at hh
    have H := mul_le_mul_of_nonneg_left hkb (show 0 ≤ 8*I by positivity)
    nlinarith only [H,IrL,hh]
  let J := Real.log F+1
  have J0 : 0 ≤ J := by
    have hF1 : (1:ℝ) ≤ F := by exact_mod_cast hF
    dsimp [J]
    linarith only [Real.log_nonneg hF1]
  have hAnchor : (⌈J/(rho^2/2)⌉₊:ℝ) ≤ 7*(I*L) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ J/(rho^2/2) by positivity)
    have hJ : J/(rho^2/2) = 2*I*J := by dsimp [I]; field_simp [hρ.ne']; ring
    rw [hJ] at hh ⊢
    change Real.log F+1 ≤ 3*L at hLog
    change J ≤ 3*L at hLog
    have H := mul_le_mul_of_nonneg_left hLog (show 0 ≤ 2*I by positivity)
    linarith
  have p0 : 0 < pD := lt_min (by norm_num) (by positivity)
  have rI : I*(rho*r) = r/rho := by dsimp [I]; field_simp [hρ.ne']; ring
  have rI1 : 1 ≤ r/rho := (le_div_iff₀ hρ).mpr (by linarith)
  have hDiff : (⌈J/pD⌉₊:ℝ) ≤ 7*(I*(rho*r))*L := by
    have hD : 1/pD ≤ 2*(r/rho) := by
      rcases le_total (1:ℝ) ((k:ℝ)/(E+1)) with hh | hh
      · change 1/min 1 ((k:ℝ)/(E+1)) ≤ _
        rw [min_eq_left hh,div_one]
        linarith
      · change 1/min 1 ((k:ℝ)/(E+1)) ≤ _
        rw [min_eq_right hh,div_div_eq_mul_div,one_mul]
        apply (div_le_iff₀ k0).mpr
        have hK : rho*r ≤ (k:ℝ) := Nat.le_ceil _
        have hh := mul_le_mul_of_nonneg_left hK (show 0 ≤ 2*(r/rho) by positivity)
        have hR : 2*(r/rho)*(rho*r)=2*r^2 := by field_simp [hρ.ne']; ring
        rw [hR] at hh
        nlinarith only [hh,hE,r1,sq_nonneg (r-1)]
    have H := Nat.ceil_lt_add_one (show 0 ≤ J/pD by positivity)
    have B : J/pD ≤ 6*(r/rho)*L := by
      rw [div_eq_mul_inv,← one_div]
      calc
        _ ≤ (3*L)*(2*(r/rho)) := mul_le_mul hLog hD (by positivity) (by positivity)
        _ = _ := by ring
    rw [rI]
    have hRL := one_le_mul_of_one_le_of_one_le rI1 hL
    nlinarith only [H,B,hRL]
  have hAnchor0 : (0:ℝ) ≤ ⌈J/(rho^2/2)⌉₊ := Nat.cast_nonneg _
  have hList : ((k*b:ℕ):ℝ)+(⌈J/pD⌉₊:ℝ) ≤ 57*I*(rho*r)*L := by linarith only [hkb,hDiff]
  have comb : (2*(base:ℝ))+(⌈J/(rho^2/2)⌉₊:ℝ)*(((k*b:ℕ):ℝ)+(⌈J/pD⌉₊:ℝ)) ≤
      1201*I^2*(rho*r)*L^2 := by
    have H := mul_le_mul hAnchor hList (by positivity : 0 ≤ ((k*b:ℕ):ℝ)+(⌈J/pD⌉₊:ℝ))
      (show 0 ≤ 7*(I*L) by positivity)
    have HH : 401*I^2*(rho*r)*L ≤ 401*I^2*(rho*r)*L^2 := by
      gcongr
      nlinarith only [hL,sq_nonneg (L-1)]
    nlinarith only [hbase,H,HH]
  push_cast
  rw [← Nat.cast_mul k b]
  change (steps:ℝ)*(2*(base:ℝ)+(⌈J/(rho^2/2)⌉₊:ℝ)*(((k*b:ℕ):ℝ)+(⌈J/pD⌉₊:ℝ))) ≤ _
  calc
    _ ≤ (13*(I*L))*(1201*I^2*(rho*r)*L^2) :=
      mul_le_mul hsteps comb (by positivity) (by positivity)
    _ = 15613*(rho⁻¹)^5*r*L^3 := by dsimp [I]; field_simp [hρ.ne']; ring
    _ ≤ _ := by gcongr; norm_num


private theorem sparse_family_log (A F : Family) (C : ℤ → Family) (rho : ℝ)
    (hA : A.Nonempty) (rho0 : 0 < rho) (hF : F.Nonempty)
    (inside : ∀ s ∈ F, C s ⊆ partners A s)
    (large : ∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card)
    (hL : 1 ≤ Real.log A.card) :
    Real.log F.card+1 ≤ 3*Real.log A.card := by
  let sumA := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)
  have h : F ⊆ sumA := by
    intro s hs
    have hc : (0:ℝ) < (C s).card :=
      (mul_pos rho0 (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le (large s hs)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hc)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp (inside s hs hx)
    exact mem_image.mpr ⟨(x,s-x),mem_product.mpr ⟨hx1,hx2⟩,by dsimp; omega⟩
  have hc : (F.card:ℝ) ≤ (A.card:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (card_le_card h).trans (card_image_le.trans_eq (card_product A A))
  have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have he := Real.log_le_log hp hc
  rw [Real.log_pow] at he
  norm_num at he
  linarith


set_option maxHeartbeats 1000000 in
theorem sparse_repair_cover_balanced_eventually (bExp : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (A F E : Family) (C : ℤ → Family) (rho : ℝ),
      (Real.log n)^(-1/9:ℝ)/8 ≤ rho → rho ≤ 1 →
      A.card = n →
      (∀ s ∈ F, C s ⊆ partners A s) →
      (∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card) →
      (∀ s ∈ F, ∀ t ∈ F,
        rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C t)).card:ℝ) → s-t ∈ E) →
      (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^bExp →
      ∃ V ⊆ A, ((V.card : ℝ) ≤ 16000*(rho⁻¹)^5 * (Real.exp (Real.log n/2) /
        (Real.log n)^((bExp:ℝ)/2) * (Real.log n)^3)) ∧ ∀ s ∈ F, CoversSum V s := by
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL1 := hlim.eventually (eventually_ge_atTop (1:ℝ))
  have hr1 := hlim.eventually ((tendsto_exp_mul_div_rpow_atTop ((bExp:ℝ)/2+1/9) (1/2)
    (by norm_num)).eventually_ge_atTop 8)
  filter_upwards [hL1,hr1,eventually_ge_atTop (1:ℕ)] with n hL hrRaw hn A F E C rho hrho rho1 hAn inside large diffSub hE
  have rho0 : 0 < rho := (by positivity : 0 < (Real.log (n:ℝ))^(-1/9:ℝ)/8).trans_le hrho
  let I := 1/rho^2
  let D : ℝ := 3
  have hI : 1 ≤ I := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hi : 0 < I := by linarith
  have hD : 1 ≤ D := by norm_num [D]
  let L : ℝ := Real.log n
  let r := Real.exp (L/2)/L^((bExp:ℝ)/2)
  let k : ℕ := ⌈rho*r⌉₊
  let b : ℕ := ⌈8*I*D*L⌉₊
  let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
  let steps : ℕ := ⌈4*I*D*L⌉₊
  let pD : ℝ := min 1 ((k:ℝ)/(E.card+1))
  have hA : A.Nonempty := card_pos.mp (by omega)
  change 1 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hrr : 1 ≤ rho*r := by
    have hr8 : 8 ≤ Real.exp (L/2)/L^((bExp:ℝ)/2+1/9) := by
      simpa only [one_div_mul_eq_div] using hrRaw
    have mid : (L^(-1/9:ℝ)/8)*r = (Real.exp (L/2)/L^((bExp:ℝ)/2+1/9))/8 := by
      dsimp [r]
      rw [Real.rpow_add hLp,show (-1/9:ℝ)= -(1/9) by norm_num,Real.rpow_neg hLp.le]
      ring
    calc
      _ ≤ (Real.exp (L/2)/L^((bExp:ℝ)/2+1/9))/8 := by linarith
      _ = _ := mid.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hrho (by positivity)
  have hrp : 0 < r := by dsimp [r]; positivity
  have hr : 1 ≤ r := hrr.trans ((mul_le_mul_of_nonneg_right rho1 hrp.le).trans_eq (one_mul _))
  have hN0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (1:ℝ) ≤ k := hrr.trans (Nat.le_ceil _)
  have hb : (1:ℝ) ≤ b := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hID : (1:ℝ) ≤ I*D := one_le_mul_of_one_le_of_one_le hI hD
    have hIDL := one_le_mul_of_one_le_of_one_le hID hL
    nlinarith only [hIDL]
  have hbNat : 0 < b := Nat.cast_pos.mp (by linarith : 0 < (b:ℝ))
  have hbase : 0 < base := by
    have hh : 8*I*((k*b:ℕ):ℝ) ≤ (base:ℝ) := Nat.le_ceil _
    have hk0 : 0 < (k:ℝ) := by linarith
    have hb0 : 0 < (b:ℝ) := by linarith
    exact Nat.cast_pos.mp ((show 0 < 8*I*((k*b:ℕ):ℝ) by positivity).trans_le hh)
  have hIeq : 1/(8*I) = rho^2/8 := by dsimp [I]; field_simp [rho0.ne']
  have hIeq' : 1/(4*I) = rho^2/4 := by dsimp [I]; field_simp [rho0.ne']
  have hbaseRows : ((k*b:ℕ):ℝ) ≤ (rho^2/8)*(base:ℝ) := by
    rw [← hIeq, one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact Nat.le_ceil _
  have hpDp : 0 < pD := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hpD1 : pD ≤ 1 := min_le_left _ _
  have hdensity : pD*E.card ≤ (k:ℝ) := by
    have hpDE : pD*((E.card:ℝ)+1) ≤ (k:ℝ) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hpDE,hpDp]
  have heq : r^2 = (n:ℝ)/L^bExp := by
    have hex : Real.exp (L/2)^2 = (n:ℝ) := by
      rw [pow_two, ← Real.exp_add, show L/2+L/2 = L by ring, Real.exp_log hN0]
    have hpow : (L^((bExp:ℝ)/2))^2 = L^bExp := by
      rw [← Real.rpow_two, ← Real.rpow_mul hLp.le, show ((bExp:ℝ)/2)*2 = bExp by ring, Real.rpow_natCast]
    dsimp [r]
    rw [div_pow, hex, hpow]
  have hrE : (E.card:ℝ) ≤ r^2 := by rw [heq]; exact hE
  by_cases hF : F.Nonempty
  · have hLog : Real.log F.card+1 ≤ D*L := by
      have hh := sparse_family_log A F C rho hA rho0 hF inside large (by rw [hAn]; exact hL)
      simpa only [hAn,D] using hh
    have hRow : ⌈(Real.log F.card+1)/(rho^2/8)⌉₊ ≤ b := by
      rw [← hIeq]
      apply Nat.ceil_mono
      rw [div_div_eq_mul_div, div_one]
      calc
        _ ≤ (D*L)*(8*I) := mul_le_mul_of_nonneg_right hLog (by positivity)
        _ = _ := by ring
    have hrounds : (1-rho^2/4)^steps*F.card < 1 := by
      rw [← hIeq']
      simpa only [steps, mul_assoc] using graph_num_rounds I (D*L) F.card hI
        (card_pos.mpr hF) hLog
    obtain ⟨V,hV,hcard,hcover⟩ :=
      sparse_repair_cover_finite A F E C rho rho0 rho1 hA inside large diffSub
        k b base steps hbase hbNat hbaseRows pD hpDp hpD1 hdensity hRow hrounds
    have hh := sparse_repair_balanced_numeric rho r L F.card E.card rho0 rho1 hrr hL
      (card_pos.mpr hF) hLog hrE
    have hb' : (24*(1/rho^2)*L:ℝ) = 8*I*D*L := by dsimp [I,D]; ring
    have hs' : (12*(1/rho^2)*L:ℝ) = 4*I*D*L := by dsimp [I,D]; ring
    dsimp only at hh
    rw [hb',hs'] at hh
    refine ⟨V,hV,(Nat.cast_le.mpr hcard).trans ?_,hcover⟩
    exact hh.trans_eq (by change _ = 16000*(rho⁻¹)^5*(r*L^3); ring)
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · simp only [card_empty, Nat.cast_zero]
      change (0:ℝ) ≤ 16000*(rho⁻¹)^5*(r*L^3)
      have hr0 : 0 ≤ r := by linarith
      positivity
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]


theorem sparse_repair_uniform_payment (L rho Delta : ℝ) (b : ℕ)
    (hL : 1 ≤ L) (hd : 0 < Delta) (hρ : Delta/8 ≤ rho)
    (hb : 3 ≤ (b:ℝ)/2) :
    16000*(rho⁻¹)^5*(Real.exp (L/2)/L^((b:ℝ)/2)*L^3) ≤
      (16000*8^5)*(Delta⁻¹)^5*Real.exp (L/2) := by
  have rho0 : 0 < rho := (div_pos hd (by norm_num)).trans_le hρ
  have hi := (inv_le_inv₀ rho0 (show 0 < Delta/8 by positivity)).mpr hρ
  have hpow := pow_le_pow_left₀ (inv_nonneg.mpr rho0.le) hi 5
  rw [inv_div,div_eq_mul_inv, mul_pow] at hpow
  have hl : (L:ℝ)^3 ≤ L^((b:ℝ)/2) := by
    exact (by
      push_cast at hb
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hL hb)
  have pay : Real.exp (L/2)/L^((b:ℝ)/2)*L^3 ≤ Real.exp (L/2) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left hl (by positivity))
  calc
    _ ≤ 16000*((8:ℝ)^5*(Delta⁻¹)^5)*Real.exp (L/2) := by gcongr
    _ = _ := by ring

theorem sparse_repair_uniform_pair_payment (L rho Delta : ℝ) (a : ℕ)
    (hL : 1 ≤ L) (hd : 0 < Delta) (hρ : Delta/8 ≤ rho) :
    L^(2*a)*(16000*(rho⁻¹)^5*(Real.exp (L/2)/L^(((4*a+12:ℕ):ℝ)/2)*L^3)) ≤
      (16000*8^5)*(Delta⁻¹)^5*Real.exp (L/2) := by
  have hL0 : 0 < L := by linarith
  have hpow : L^(((4*a+12:ℕ):ℝ)/2) = L^(2*a)*L^((12:ℝ)/2) := by
    rw [← Real.rpow_natCast,← Real.rpow_add hL0]
    congr 1
    push_cast
    ring
  calc
    _ = 16000*(rho⁻¹)^5*(Real.exp (L/2)/L^((12:ℝ)/2)*L^3) := by
      rw [hpow]
      field_simp [hd.ne', (show rho ≠ 0 from (lt_of_lt_of_le (div_pos hd (by norm_num)) hρ).ne'),hL0.ne', (Real.rpow_pos_of_pos hL0 (12/2:ℝ)).ne'] <;> ring
    _ ≤ _ := sparse_repair_uniform_payment L rho Delta 12 hL hd hρ (by norm_num)

end PSCC

