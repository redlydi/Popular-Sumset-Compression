import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PSCC
open Filter Asymptotics
open scoped Topology

theorem placement_numeric_ceil_sqrt {L : ℝ} (hL : 1 ≤ L) :
    0 < (⌈Real.sqrt L⌉₊:ℝ) ∧ (⌈Real.sqrt L⌉₊:ℝ) ≤ 2*L^(1/2:ℝ) := by
  have hs : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  have h1 := Nat.le_ceil (Real.sqrt L)
  have h2 := Nat.ceil_lt_add_one ((zero_le_one.trans hs))
  exact ⟨by linarith, by rw [← Real.sqrt_eq_rpow]; linarith⟩

theorem placement_numeric_log_small (a : ℝ) (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ Real.log L ≤ a*L^(1/4:ℝ) := by
  have h := (isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4))) ha
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with L hL he
  refine ⟨hL,?_⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
    abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hL) _)] using he

theorem placement_numeric_cube_subexp :
    ∀ᶠ L : ℝ in atTop, (100*(⌈Real.sqrt L⌉₊:ℝ))^⌈Real.sqrt L⌉₊ ≤ Real.exp (L/40) := by
  filter_upwards [placement_numeric_log_small (1/160) (by norm_num),
    eventually_ge_atTop (Real.exp (Real.log 200))] with L ⟨hL,hlog⟩ hlarge
  let d := ⌈Real.sqrt L⌉₊
  have L0 : 0 < L := by linarith
  obtain ⟨hd0,hd⟩ := placement_numeric_ceil_sqrt hL
  have h200 : Real.log 200 ≤ Real.log L := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlarge
  have hdL : (d:ℝ) ≤ 2*L := hd.trans
    (mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/2:ℝ)≤1))) (by norm_num))
  have hl := Real.log_le_log (show 0 < 100*(d:ℝ) by positivity)
    (show 100*(d:ℝ) ≤ 200*L by linarith only [hdL])
  rw [Real.log_mul (by norm_num : (200:ℝ)≠0) L0.ne'] at hl
  have hld : Real.log (100*(d:ℝ)) ≤ 2*Real.log L := by linarith only [hl,h200]
  apply (Real.log_le_log_iff (pow_pos (by positivity) _) (Real.exp_pos _)).mp
  rw [Real.log_pow,Real.log_exp]
  change (d:ℝ)*Real.log (100*(d:ℝ)) ≤ L/40
  calc
    _ ≤ (2*L^(1/2:ℝ))*(2*Real.log L) := by
      exact mul_le_mul hd hld (by
        exact Real.log_nonneg (by
          have hdn : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast hd0.ne')
          have hd' : (1:ℝ) ≤ d := by exact_mod_cast hdn
          linarith)) (by positivity)
    _ ≤ (2*L^(1/2:ℝ))*(2*((1/160:ℝ)*L^(1/4:ℝ))) := by gcongr
    _ = L^(3/4:ℝ)/40 := by
      rw [show (3/4:ℝ)=1/2+1/4 by norm_num,Real.rpow_add L0]
      ring
    _ ≤ L/40 := by
      gcongr
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (3/4:ℝ)≤1))

theorem placement_numeric_rpow (x : ℝ) (hx : 0 < x) (t : ℝ) :
    x^t = Real.exp (t*Real.log x) := by rw [Real.rpow_def_of_pos hx,mul_comm]

theorem placement_candidate_probability_eventually (gamma : ℝ) (hg : 0 < gamma) :
    ∀ᶠ n : ℝ in atTop, ∀ M : ℝ, 0 < M → M ≤ 2*gamma*Real.sqrt n →
     n^(-55/100:ℝ) ≤ 1/(M*(100*(⌈Real.sqrt (Real.log n)⌉₊:ℝ))^⌈Real.sqrt (Real.log n)⌉₊) := by
  have h := Real.tendsto_log_atTop.eventually placement_numeric_cube_subexp
  have h' := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (40*Real.log (2*gamma))))
  filter_upwards [eventually_ge_atTop (1:ℝ),h,h'] with n hn hpow hnlarge M hM hMb
  let L := Real.log n
  let d := ⌈Real.sqrt L⌉₊
  have hn0 : 0 < n := by linarith
  have hL : 1 ≤ L := (le_max_left _ _).trans hnlarge
  have hLg : 40*Real.log (2*gamma) ≤ L := (le_max_right _ _).trans hnlarge
  obtain ⟨hd0,_⟩ := placement_numeric_ceil_sqrt hL
  have hp0 : 0 < (100*(d:ℝ))^d := pow_pos (by positivity) _
  have gbound : 2*gamma ≤ Real.exp (L/40) := by
    rw [← Real.exp_log (by positivity : 0 < 2*gamma)]
    exact Real.exp_le_exp.mpr (by linarith)
  change _ ≤ 1/(M*(100*(d:ℝ))^d)
  rw [placement_numeric_rpow n hn0]
  apply (le_div_iff₀ (mul_pos hM hp0)).mpr
  calc
    _ ≤ Real.exp ((-55/100:ℝ)*L)*((Real.exp (L/40)*Real.exp ((1/2:ℝ)*L))*Real.exp (L/40)) := by
      have hh : M ≤ Real.exp (L/40)*Real.exp ((1/2:ℝ)*L) := hMb.trans (by
        rw [Real.sqrt_eq_rpow,placement_numeric_rpow n hn0]
        exact mul_le_mul_of_nonneg_right gbound (by positivity))
      gcongr
    _ = 1 := by rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]; convert Real.exp_zero using 1; ring


theorem placement_axis_failure_sum_eventually :
    ∀ᶠ n : ℝ in atTop, ∀ X p : ℝ, n^(95/100:ℝ) ≤ X → n^(-55/100:ℝ) ≤ p →
      let d := (⌈Real.sqrt (Real.log n)⌉₊:ℝ)
      d*(9*d^2)/(X*p/2)/n^(-1/100:ℝ) ≤ n^(-1/5:ℝ) := by
  have hh := Real.tendsto_log_atTop.eventually (placement_numeric_log_small (1/100) (by norm_num))
  have hh' := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 144))
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,hh'] with n hn ⟨hL,hlog⟩ hlarge X p hX hp
  intro d
  let L := Real.log n
  have hn0 : 0 < n := by linarith
  have hL0 : 0 < L := by linarith
  obtain ⟨hd0,hd⟩ := placement_numeric_ceil_sqrt hL
  have hd' : d ≤ 2*L^(1/2:ℝ) := hd
  have hd0' : 0 < d := hd0
  have hLpow : L^(1/4:ℝ) ≤ L := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4:ℝ)≤1))
  have hlog' : Real.log L ≤ L/100 := hlog.trans (by linarith)
  have he : 72*L^(3/2:ℝ) ≤ Real.exp ((19/100:ℝ)*L)/2 := by
    have h144 : Real.log 144 ≤ L/100 := by linarith only [hlarge]
    have he' : (144:ℝ)*L^(3/2:ℝ) ≤ Real.exp ((19/100:ℝ)*L) := by
      apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hL0 _).ne',
        Real.log_rpow hL0,Real.log_exp]
      linarith only [h144,hlog',hL]
    linarith
  have hnum : d*(9*d^2) ≤ Real.exp ((19/100:ℝ)*L)/2 := by
    calc
      _ ≤ (2*L^(1/2:ℝ))*(9*(2*L^(1/2:ℝ))^2) := by gcongr
      _ = 72*L^(3/2:ℝ) := by
        have hr : (L^(1/2:ℝ))^3 = L^(3/2:ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; norm_num
        linear_combination 72*hr
      _ ≤ _ := he
  rw [placement_numeric_rpow n hn0] at hX hp ⊢
  rw [placement_numeric_rpow n hn0]
  have hX0 := (Real.exp_pos _).trans_le hX
  have hp0 := (Real.exp_pos _).trans_le hp
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  apply (div_le_iff₀ (by positivity : 0 < X*p/2)).mpr
  refine hnum.trans ?_
  calc
    _ = (Real.exp ((-1/5:ℝ)*L)*Real.exp ((-1/100:ℝ)*L))*
        (Real.exp ((95/100:ℝ)*L)*Real.exp ((-55/100:ℝ)*L)/2) := by
          rw [← Real.exp_add,← Real.exp_add,← mul_div_assoc,← Real.exp_add]
          congr 2
          ring
    _ ≤ _ := by gcongr

noncomputable def paperPlacementMissExponent (eta b : ℝ) : ℝ :=
  min (1/10) (eta/(400*(1+b)))

theorem placement_root_and_axis_failure_eventually (eta b : ℝ) (he : 0 < eta) (hb : 0 ≤ b) :
    0 < paperPlacementMissExponent eta b ∧
    ∀ᶠ n : ℝ in atTop, ∀ k : ℕ, Real.log n/(200*(1+b)) ≤ (k:ℝ) →
      n^(-1/5:ℝ) + (8/3:ℝ)*Real.exp (-eta*(k:ℝ)) ≤ n^(-paperPlacementMissExponent eta b) := by
  let g := paperPlacementMissExponent eta b
  have g0 : 0 < g := lt_min (by norm_num) (by positivity)
  have g1 : g ≤ 1/10 := min_le_left _ _
  have g2 : 2*g ≤ eta/(200*(1+b)) := by
    have hg : g ≤ eta/(400*(1+b)) := min_le_right _ _
    calc
      _ ≤ 2*(eta/(400*(1+b))) := by linarith
      _ = _ := by field_simp [show 1+b ≠ 0 by positivity]; ring
  refine ⟨g0,?_⟩
  have h := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.log (11/3)/g))
  filter_upwards [eventually_ge_atTop (1:ℝ),h] with n hn hnlarge k hk
  let L := Real.log n
  have hn0 : 0 < n := by linarith
  have hL : 0 ≤ L := Real.log_nonneg hn
  have hl : Real.log (11/3) ≤ g*L := by
    have hh := (div_le_iff₀ g0).mp hnlarge
    simpa only [mul_comm] using hh
  have hk' : (eta/(200*(1+b)))*L ≤ eta*(k:ℝ) := by
    calc
      _ = eta*(L/(200*(1+b))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hk he.le
  rw [placement_numeric_rpow n hn0,placement_numeric_rpow n hn0]
  calc
    _ ≤ Real.exp ((-2*g)*L) + (8/3:ℝ)*Real.exp ((-2*g)*L) := by
      apply add_le_add
      · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [g1]) hL)
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Real.exp_le_exp.mpr
        have hh := mul_le_mul_of_nonneg_right g2 hL
        linarith
    _ = (11/3:ℝ)*Real.exp ((-2*g)*L) := by ring
    _ ≤ Real.exp (g*L)*Real.exp ((-2*g)*L) := by
      gcongr
      rw [← Real.exp_log (by norm_num : (0:ℝ)<11/3)]
      exact Real.exp_le_exp.mpr hl
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end PSCC

