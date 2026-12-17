import PSCC
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp

namespace PSCC

open Filter Asymptotics

theorem log_sq_eventually_le_linear (c : ℝ) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, Real.log L ^ 2 ≤ c*L := by
  have hh := (isLittleO_log_rpow_rpow_atTop (s := (1:ℝ)) (2:ℝ) (by norm_num)).def hc
  have hL : ∀ᶠ x : ℝ in atTop, 0 ≤ x := eventually_ge_atTop 0
  filter_upwards [hh,hL] with x hx hx0
  have hx' : |Real.log x ^ (2:ℕ)| ≤ c*x := by
    simpa only [Real.rpow_two, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg hx0, Nat.cast_ofNat] using hx
  rwa [abs_of_nonneg (sq_nonneg _)] at hx'

theorem bohr_entropy_envelope (K e c : ℝ) (hK : 0 < K) (he : 0 < e) (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ k J : ℝ, 1 ≤ k → k ≤ K*Real.log L →
      L ≤ J → J ≤ 2*L → k*Real.log (4000*k*J^2/e) ≤ c*L := by
  let A := |Real.log (16000*K/e)|+3
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < K*A := mul_pos hK hA
  filter_upwards [log_sq_eventually_le_linear (c/(K*A)) (div_pos hc hB),
    eventually_ge_atTop (Real.exp 1)] with L hb hL k J hk hkK hj hJ
  have hLp : 0 < L := (Real.exp_pos 1).trans_le hL
  have hlog : 1 ≤ Real.log L := (Real.le_log_iff_exp_le hLp).mpr hL
  have hk0 : 0 ≤ k := by linarith
  have hJp : 0 < J := hLp.trans_le hj
  have hkL : k ≤ K*L := hkK.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_self hLp.le) hK.le)
  have hj2 : J^2 ≤ (2*L)^2 := (sq_le_sq₀ hJp.le (by positivity)).mpr hJ
  have h1 : 4000*k*J^2/e ≤ (16000*K/e)*L^3 := by
    have hh := mul_le_mul hkL hj2 (sq_nonneg _) (mul_nonneg hK.le hLp.le)
    apply (div_le_iff₀ he).mpr
    have heq : (16000*K/e*L^3)*e = 4000*((K*L)*(2*L)^2) := by
      field_simp [he.ne'];
      ring
    rw [heq]
    nlinarith only [hh]
  have h2 := Real.log_le_log (show 0 < 4000*k*J^2/e by positivity) h1
  have hp : 0 < 16000*K/e := by positivity
  rw [Real.log_mul hp.ne' (pow_ne_zero _ hLp.ne'), Real.log_pow] at h2
  have h3 : Real.log (4000*k*J^2/e) ≤ A*Real.log L := by
    have hu := mul_le_mul_of_nonneg_left hlog (abs_nonneg (Real.log (16000*K/e)))
    dsimp [A]
    nlinarith only [h2,hu,le_abs_self (Real.log (16000*K/e))]
  calc
    _ ≤ k*(A*Real.log L) := mul_le_mul_of_nonneg_left h3 hk0
    _ ≤ (K*Real.log L)*(A*Real.log L) :=
      mul_le_mul_of_nonneg_right hkK (mul_nonneg hA.le (by linarith))
    _ = (K*A)*(Real.log L)^2 := by ring
    _ ≤ (K*A)*(c/(K*A)*L) := mul_le_mul_of_nonneg_left hb hB.le
    _ = _ := by field_simp [hB.ne']

end PSCC


namespace PSCC
open Filter

/-- All larger radii inherit the entropy budget of the smallest radius. -/
theorem bohr_all_radius_budgets (K e : ℝ) (hK : 0 < K) (he : 0 < e) :
    ∀ᶠ L : ℝ in atTop, ∀ k J r : ℝ, 1 ≤ k → k ≤ K*Real.log L →
      L ≤ J → J ≤ 2*L → e/(2000*k*J^2) ≤ r →
      k*Real.log (2/r) ≤ Real.log (1+e^2/2)*J ∧
      k*Real.log (2/r) ≤ Real.log 2*J ∧
      k*Real.log (2/r) ≤ L/100 := by
  let c := min (Real.log (1+e^2/2)) (min (Real.log 2) (1/100))
  have h1 : 0 < Real.log (1+e^2/2) := Real.log_pos (by nlinarith)
  have h2 : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hc : 0 < c := lt_min h1 (lt_min h2 (by norm_num))
  filter_upwards [bohr_entropy_envelope K e c hK he hc, eventually_ge_atTop (1:ℝ)]
    with L hL hL1 k J r hk hkK hj hJ hr
  have hk0 : 0 < k := by linarith
  have hj0 : 0 < J := by linarith
  have rh : 0 < e/(2000*k*J^2) := by positivity
  have rp : 0 < r := rh.trans_le hr
  have hrec : 2/(e/(2000*k*J^2)) = 4000*k*J^2/e := by
    field_simp [he.ne',hk0.ne',hj0.ne'];
    ring
  have hr' : 2/r ≤ 4000*k*J^2/e := by
    rw [← hrec]
    exact div_le_div_of_nonneg_left (by norm_num) rh hr
  have h := (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hr') hk0.le).trans
    (hL k J hk hkK hj hJ)
  have hmin1 : c ≤ Real.log (1+e^2/2) := min_le_left _ _
  have hmin2 : c ≤ Real.log 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmin3 : c ≤ 1/100 := (min_le_right _ _).trans (min_le_right _ _)
  have hLp : 0 ≤ L := by linarith
  refine ⟨h.trans ?_,h.trans ?_, h.trans ?_⟩
  · exact (mul_le_mul_of_nonneg_right hmin1 hLp).trans (mul_le_mul_of_nonneg_left hj h1.le)
  · exact (mul_le_mul_of_nonneg_right hmin2 hLp).trans (mul_le_mul_of_nonneg_left hj h2.le)
  · simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_right hmin3 hLp

theorem bohr_radius_card_power (n N r k : ℝ) (hn : 0 < n) (hN : n ≤ N)
    (hr : 0 < r) (h : k*Real.log (2/r) ≤ Real.log n / 100) :
    n ^ (99/100 : ℝ) ≤ N*(r/2)^k := by
  have hN0 : 0 < N := hn.trans_le hN
  have hr2 : 0 < r/2 := by positivity
  have hh : Real.log (2/r) = -(Real.log (r/2)) := by
    rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) hr.ne', 
      Real.log_div hr.ne' (by norm_num : (2:ℝ) ≠ 0)]
    ring
  rw [hh] at h
  have hm := Real.log_le_log hn hN
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hn _) (by positivity)).mp
  rw [Real.log_rpow hn, Real.log_mul hN0.ne' (Real.rpow_pos_of_pos hr2 _).ne',
    Real.log_rpow hr2]
  linarith only [h,hm]

end PSCC


namespace PSCC
open Filter

/-- Uniform in the cyclic model, once its size divided by the exceptional
    fibre threshold is at most a fixed power of log n. -/
theorem short_radius_budget_eventually (e C : ℝ) (e0 : 0 < e) (C0 : 0 < C) (d : ℕ) :
    ∀ᶠ n : ℝ in atTop, ∀ N m j k : ℕ,
      n ≤ N → (N:ℝ)/(m+1) ≤ C*(Real.log n)^d →
      Real.log n ≤ j → (j:ℝ) ≤ 2*Real.log n → 0 < k →
      let κ := e^2/1000
      (k:ℝ)*(κ/2)^2/4 ≤ (2/κ)*Real.log ((N:ℝ)/(m+1)) + (κ/2)^2/4 →
      let t := e/(1000*k)
      (k:ℝ)*Real.log (2/t) ≤ j*Real.log (1+e^2/2) ∧
      (k:ℝ)*Real.log (4/(t/j)) ≤ j*Real.log 2 ∧
      n^(99/100:ℝ) ≤ (N:ℝ)*((t/j/(2*j))/2)^k := by
  let κ := e^2/1000
  let v := (κ/2)^2/4
  let D := |Real.log C|+d
  let K := ((2/κ)*D)/v+1
  have κp : 0 < κ := by unfold κ; positivity
  have vp : 0 < v := by unfold v; positivity
  have D0 : 0 ≤ D := by unfold D; positivity
  have Kp : 0 < K := by unfold K; positivity
  have evt := Real.tendsto_log_atTop.eventually (bohr_all_radius_budgets K e Kp e0)
  have lge := Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)
  filter_upwards [evt,lge,eventually_ge_atTop (1:ℝ)] with n ev large hn N m j k hN hmodel hj hj' hk
  dsimp only
  intro hr
  let t := e/(1000*(k:ℝ))
  have hr' : (k:ℝ)*v ≤ (2/κ)*Real.log ((N:ℝ)/(m+1))+v := by
    simpa [v,κ,mul_div_assoc] using hr
  let L := Real.log n
  have np : 0 < n := by linarith
  have jp : 0 < (j:ℝ) := (Real.exp_pos 1).trans_le (large.trans hj)
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast (Nat.cast_pos.mp jp)
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have Lp : 0 < L := (Real.exp_pos 1).trans_le large
  have ll : 1 ≤ Real.log L := (Real.le_log_iff_exp_le Lp).mpr large
  have nN : 0 < (N:ℝ) := np.trans_le hN
  have logR : Real.log ((N:ℝ)/(m+1)) ≤ D*Real.log L := by
    refine (Real.log_le_log (div_pos nN (by positivity)) hmodel).trans ?_
    change Real.log (C*L^d) ≤ _
    rw [Real.log_mul C0.ne' (pow_ne_zero d Lp.ne'),Real.log_pow]
    unfold D
    nlinarith only [le_abs_self (Real.log C),mul_le_mul_of_nonneg_left ll (abs_nonneg (Real.log C))]
  have rank : (k:ℝ) ≤ K*Real.log L := by
    apply (mul_le_mul_right vp).mp
    have H := mul_le_mul_of_nonneg_left logR (by positivity : 0 ≤ 2/κ)
    have H' := mul_le_mul_of_nonneg_left ll vp.le
    have eq : K * Real.log L * v = (2/κ)*(D*Real.log L)+v*Real.log L := by
      unfold K
      field_simp
      ring
    rw [eq]
    linarith only [hr',H,H']
  have tp : 0 < t := by unfold t; positivity
  have lo : e/(2000*k*(j:ℝ)^2) = t/j/(2*j) := by
    unfold t
    field_simp [kp.ne',jp.ne'] <;> try ring <;> norm_num
  have ha : e/(2000*k*(j:ℝ)^2) ≤ t := by
    rw [lo]
    exact (div_le_self (by positivity) (show (1:ℝ) ≤ 2*j by linarith)).trans (div_le_self tp.le j1)
  have hb : e/(2000*k*(j:ℝ)^2) ≤ t/j/2 := by
    rw [lo]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have hpp := (ev k j t k1 rank hj hj' ha).1
  have hqq := (ev k j (t/j/2) k1 rank hj hj' hb).2.1
  have hpw := (ev k j (t/j/(2*j)) k1 rank hj hj' lo.le).2.2
  change (k:ℝ)*Real.log (2/t) ≤ j*Real.log (1+e^2/2) ∧
    (k:ℝ)*Real.log (4/(t/j)) ≤ j*Real.log 2 ∧ _
  refine ⟨hpp.trans_eq (mul_comm _ _),?_,?_⟩
  · have eq : 2/(t/j/2) = 4/(t/j) := by field_simp [tp.ne',jp.ne']; ring
    rw [eq] at hqq
    exact hqq.trans_eq (mul_comm _ _)
  · have H := bohr_radius_card_power n N (t/j/(2*j)) k np hN (by positivity) hpw
    simpa [Real.rpow_natCast] using H

end PSCC
