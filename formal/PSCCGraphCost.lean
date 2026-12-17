import PSCC
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp

namespace PSCC

set_option maxHeartbeats 1000000 in
/-- Ceiling budgets for one deterministic exceptional-cover round.  P is
the polylogarithmic length factor, r the reduced square-root scale. -/
theorem graph_round_cost_bound
    (r L P I D δ : ℝ) (hr : 1 ≤ r) (hL : 1 ≤ L) (hP : 1 ≤ P)
    (hI : 1 ≤ I) (hD : 1 ≤ D) (hδ : 0 < δ)
    (T E : ℕ) (hT : 1 ≤ T) (hlog : Real.log T + 1 ≤ D*L)
    (hE : (E:ℝ) ≤ r^2) :
    let k : ℕ := ⌈r⌉₊
    let b : ℕ := ⌈8*I*D*L⌉₊
    let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
    let pDiff : ℝ := min 1 ((k:ℝ)/(E+1))
    let pAnchor : ℝ := δ/(4*P)
    ((2*base + ⌈(Real.log T+1)/pAnchor⌉₊ *
      (k*b + ⌈(Real.log T+1)/pDiff⌉₊) : ℕ) : ℝ) ≤
      (2*(16*I*(8*I*D+1)+1) + (4*D/δ+1)*(2*(8*I*D+1)+(3*D+1))) *
        (r*L*L*P) := by
  dsimp only
  let k : ℕ := ⌈r⌉₊
  let b : ℕ := ⌈8*I*D*L⌉₊
  let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
  let u : ℝ := Real.log T+1
  have hlog' : u ≤ D*L := hlog
  let pD : ℝ := min 1 ((k:ℝ)/(E+1))
  let pA : ℝ := δ/(4*P)
  let cB : ℝ := 8*I*D+1
  let cA : ℝ := 4*D/δ+1
  let cD : ℝ := 3*D+1
  let c0 : ℝ := 16*I*cB+1
  have hp0 : 0 < P := by linarith
  have hi0 : 0 < I := by linarith
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < L := by linarith
  have hd0 : 0 < D := by linarith
  have cBp : 0 ≤ cB := by dsimp [cB]; positivity
  have cAp : 0 ≤ cA := by dsimp [cA]; positivity
  have cDp : 0 ≤ cD := by dsimp [cD]; positivity
  have c0p : 0 ≤ c0 := by dsimp [c0]; positivity
  have hu : 0 ≤ u := by
    dsimp [u]
    linarith [Real.log_nonneg (by exact_mod_cast hT : (1:ℝ) ≤ T)]
  have he : 0 < (E:ℝ)+1 := by positivity
  have hkr : r ≤ (k:ℝ) := Nat.le_ceil _
  have hk0 : 0 < (k:ℝ) := hr0.trans_le hkr
  have hku : (k:ℝ) ≤ 2*r := (Nat.ceil_lt_add_one hr0.le).le.trans (by linarith)
  have hbu : (b:ℝ) ≤ cB*L := (Nat.ceil_lt_add_one (by positivity)).le.trans (by
    dsimp [cB]
    linarith)
  have hkb : ((k*b:ℕ):ℝ) ≤ (2*cB)*(r*L) := by
    rw [Nat.cast_mul]
    have hh := mul_le_mul hku hbu (by positivity : 0 ≤ (b:ℝ)) (by positivity : 0 ≤ 2*r)
    exact hh.trans_eq (by ring)
  have hb0 : (base:ℝ) ≤ c0*(r*L) := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*I*((k*b:ℕ):ℝ))
    have hg := mul_le_mul_of_nonneg_left hkb (show 0 ≤ 8*I by positivity)
    have hrl : 1 ≤ r*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hL)]
    dsimp [c0]
    change (base:ℝ) ≤ _
    have hhh : (base:ℝ) < 8*I*((k*b:ℕ):ℝ)+1 := hh
    nlinarith only [hhh,hg,hrl]
  have hA0 : 0 < pA := by dsimp [pA]; positivity
  have hAu : ((⌈u/pA⌉₊ : ℕ) : ℝ) ≤ cA*(L*P) := by
    have ha := (Nat.ceil_lt_add_one (div_nonneg hu hA0.le)).le
    have hh : u/pA ≤ (4*D/δ)*(L*P) := by
      dsimp [pA]
      calc
        _ = (u*(4*P))/δ := by rw [div_div_eq_mul_div]
        _ ≤ ((D*L)*(4*P))/δ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlog' (by positivity)) hδ.le
        _ = _ := by ring
    have hLP : 1 ≤ L*P := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hP)]
    dsimp [cA]
    nlinarith only [ha,hh,hLP]
  have hD0 : 0 < pD := lt_min (by norm_num) (div_pos hk0 he)
  have hDu : ((⌈u/pD⌉₊ : ℕ) : ℝ) ≤ cD*(r*L) := by
    have he' : ((E:ℝ)+1)/(k:ℝ) ≤ 2*r := by
      apply (div_le_iff₀ hk0).mpr
      have hh := mul_le_mul_of_nonneg_left hkr (show 0 ≤ 2*r by positivity)
      nlinarith [sq_nonneg (r-1)]
    have hb' : u/pD ≤ (3*D)*(r*L) := by
      dsimp [pD]
      by_cases h : 1 ≤ (k:ℝ)/((E:ℝ)+1)
      · rw [min_eq_left h, div_one]
        have hh := mul_le_mul_of_nonneg_right hr (show 0 ≤ D*L by positivity)
        nlinarith only [hlog',hh,show 0 ≤ D*L by positivity]
      · rw [min_eq_right (le_of_not_ge h), div_div_eq_mul_div, mul_div_assoc]
        have hh := mul_le_mul (show u ≤ D*L from hlog) he' (div_nonneg he.le hk0.le)
          (show 0 ≤ D*L by positivity)
        have hrl : 0 ≤ D*(r*L) := by positivity
        nlinarith only [hh,hrl]
    have hh := Nat.ceil_lt_add_one (div_nonneg hu hD0.le)
    have hrl : 1 ≤ r*L := by nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hL)]
    dsimp [cD]
    nlinarith only [hh,hb',hrl]
  change ((2*base + ⌈u/pA⌉₊ * (k*b + ⌈u/pD⌉₊) : ℕ) : ℝ) ≤
    (2*c0 + cA*(2*cB+cD))*(r*L*L*P)
  push_cast
  have hpair : (k:ℝ)*(b:ℝ)+((⌈u/pD⌉₊ : ℕ):ℝ) ≤ (2*cB+cD)*(r*L) := by
    push_cast at hkb
    convert add_le_add hkb hDu using 1
    ring
  have hmul := mul_le_mul hAu hpair
    (show 0 ≤ (k:ℝ)*(b:ℝ)+((⌈u/pD⌉₊ : ℕ):ℝ) by positivity)
    (show 0 ≤ cA*(L*P) by positivity)
  have hLP : 1 ≤ L*P := by nlinarith [mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hP)]
  have hbase := mul_le_mul_of_nonneg_right hLP (show 0 ≤ c0*(r*L) by positivity)
  have hbScaled := hb0.trans (by simpa only [one_mul] using hbase)
  calc
    _ ≤ 2*(L*P*(c0*(r*L))) + cA*(L*P)*((2*cB+cD)*(r*L)) :=
      add_le_add (mul_le_mul_of_nonneg_left hbScaled (by norm_num)) hmul
    _ = _ := by ring

end PSCC


namespace PSCC

/-- Enough shrinking rounds to make the integer remainder cardinality zero. -/
theorem graph_num_rounds (I M : ℝ) (T : ℕ) (hI : 1 ≤ I) (hT : 1 ≤ T)
    (hlog : Real.log T+1 ≤ M) :
    (1-1/(4*I)) ^ (⌈4*I*M⌉₊ : ℕ) * (T:ℝ) < 1 := by
  let a := 1/(4*I)
  let steps : ℕ := ⌈4*I*M⌉₊
  have hp : 0 < 4*I := by linarith
  have ha : 0 < a := one_div_pos.mpr hp
  have hα : 0 ≤ 1-a := by
    have hh : a ≤ 1 := by
      dsimp [a]
      apply (div_le_iff₀ hp).mpr
      linarith
    linarith
  have hh : 1-a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
  have he := pow_le_pow_left₀ hα hh steps
  have hTk : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hz : (T:ℝ) ≤ Real.exp (M-1) := by
    calc
      (T:ℝ) = Real.exp (Real.log T) := (Real.exp_log hTk).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have hs : M ≤ (steps:ℝ)*a := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (4*I*M)) ha.le
    have e : (4*I*M)*a = M := by dsimp [a]; field_simp [show I ≠ 0 by linarith]
    rwa [e] at h
  change (1-a)^steps*(T:ℝ) < 1
  calc
    _ ≤ (Real.exp (-a))^steps * Real.exp (M-1) :=
      mul_le_mul he hz hTk.le (by positivity)
    _ = Real.exp ((steps:ℝ)*(-a)+(M-1)) := by rw [← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [hs])
    _ < _ := by simp

end PSCC


namespace PSCC
open Filter

theorem graph_reduced_scale (B : ℕ) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ 1 ≤ Real.exp (L/2) / L^(B+5) := by
  have hh := (tendsto_exp_mul_div_rpow_atTop ((B+5 : ℕ) : ℝ) (1/2) (by norm_num)).eventually_ge_atTop 1
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with x he hx
  refine ⟨hx,?_⟩
  simpa only [one_div_mul_eq_div, Real.rpow_natCast] using he

theorem graph_scale_powers (B : ℕ) (L : ℝ) (hL : 1 ≤ L) :
    let r := Real.exp (L/2) / L^(B+5)
    Real.exp L / L^(2*B+14) ≤ r^2 ∧
      r*L*L*L^B = Real.exp (L/2)/L^3 := by
  dsimp only
  have hp : 0 < L := by linarith
  have hL0 := hp.ne'
  have he : Real.exp (L/2)^2 = Real.exp L := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have h2 : (L^(B+5))^2 = L^(2*B+10) := by
    rw [← pow_mul]
    congr 1
    omega
  have hpow : L^(2*B+10) ≤ L^(2*B+14) := by
    apply pow_le_pow_right₀ hL
    omega
  constructor
  · rw [div_pow, he, h2]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
  · rw [show B+5 = B+2+3 by omega, pow_add, pow_add]
    field_simp [hL0];
    ring

end PSCC


namespace PSCC
open Filter

theorem graph_total_cost_asymptotic (B : ℕ) (I D δ : ℝ)
    (hI : 1 ≤ I) (hD : 1 ≤ D) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ T E : ℕ, 1 ≤ T →
      Real.log T+1 ≤ D*L → (E:ℝ) ≤ Real.exp L/L^(2*B+14) →
      let P := L^B
      let k : ℕ := ⌈Real.exp (L/2)/L^(B+5)⌉₊
      let b : ℕ := ⌈8*I*D*L⌉₊
      let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
      let steps : ℕ := ⌈4*I*D*L⌉₊
      let pDiff : ℝ := min 1 ((k:ℝ)/(E+1))
      let pAnchor : ℝ := δ/(4*P)
      ((steps*(2*base + ⌈(Real.log T+1)/pAnchor⌉₊ *
        (k*b + ⌈(Real.log T+1)/pDiff⌉₊)) : ℕ) : ℝ) ≤ C*(Real.exp (L/2)/L^2) := by
  let c := 2*(16*I*(8*I*D+1)+1) + (4*D/δ+1)*(2*(8*I*D+1)+(3*D+1))
  have hi : 0 < I := by linarith
  have hd : 0 < D := by linarith
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨(4*I*D+1)*c, by positivity, ?_⟩
  filter_upwards [graph_reduced_scale B] with L hL T E hT hlog hE
  obtain ⟨hL,hr⟩ := hL
  let r := Real.exp (L/2)/L^(B+5)
  let P := L^B
  have hl : 0 < L := by linarith
  have hP : 1 ≤ P := one_le_pow₀ hL
  obtain ⟨he,hs⟩ := graph_scale_powers B L hL
  change _ ≤ r^2 at he
  change r*L*L*P = Real.exp (L/2)/L^3 at hs
  have hb := graph_round_cost_bound r L P I D δ hr hL hP hI hD hδ T E hT hlog (hE.trans he)
  dsimp only at hb ⊢
  rw [Nat.cast_mul]
  have hsteps : ((⌈4*I*D*L⌉₊ : ℕ):ℝ) ≤ (4*I*D+1)*L :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hc0 : 0 ≤ c*(r*L*L*P) := by
    positivity
  refine (mul_le_mul hsteps hb (by positivity) (by positivity)).trans_eq ?_
  change ((4*I*D+1)*L)*(c*(r*L*L*P)) = ((4*I*D+1)*c)*(Real.exp (L/2)/L^2)
  rw [hs]
  field_simp [hl.ne'];
  ring

end PSCC

