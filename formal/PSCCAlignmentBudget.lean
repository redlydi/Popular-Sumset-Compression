import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semiring

open Filter
open scoped Topology
namespace PSCC

/-- Two logarithmic inequalities suffice for the exact alignment budget. -/
theorem alignment_budget_of_logs (D : ℕ) (Q R L ε : ℝ)
    (hD : 0 < D) (hQ : 0 < Q) (hR : 0 < R)
    (hcut : Real.log (4*(D:ℝ)) + ((D:ℝ)+1)*Real.log Q ≤ Real.log R)
    (hmass : Real.log 2 + (D:ℝ)*Real.log Q ≤ ε*L) :
    2*(D:ℝ)/((1/Q)*R) ≤ (1/Q)^D/2 ∧
      Real.exp (-ε*L) ≤ (1/Q)^D/2 := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  have hx : 4*(D:ℝ)*Q^(D+1) ≤ R := by
    apply (Real.log_le_log_iff (by positivity) hR).mp
    rw [Real.log_mul (by positivity : 4*(D:ℝ) ≠ 0) (by positivity : Q^(D+1) ≠ 0),
      Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact hcut
  have hy : 2*Q^D ≤ Real.exp (ε*L) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : Q^D ≠ 0),
      Real.log_pow, Real.log_exp]
    exact hmass
  rw [div_pow, one_pow, div_div]
  constructor
  · have eq : (1/Q)*R = R/Q := by ring
    rw [eq, div_div_eq_mul_div]
    apply (div_le_div_iff₀ hR (by positivity)).mpr
    rw [pow_succ] at hx
    nlinarith only [hx]
  · have he : Real.exp (-ε*L) = 1/Real.exp (ε*L) := by
      rw [neg_mul, Real.exp_neg, one_div]
    rw [he]
    exact (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr (by simpa [mul_comm] using hy)

/-- Uniform alignment budget for all coordinate scales in the source range. -/
theorem alignment_eventual_budget (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ D m : ℕ, 0 < D → (D:ℝ) ≤ Real.log L / Real.log 2 →
      2 ≤ m → Real.log (m:ℝ) ≤ 2*Real.sqrt L →
      let d := ⌈Real.sqrt L⌉₊
      let R := ⌈Real.exp (L^(3/4:ℝ))⌉₊
      let q := 1/(100*(d:ℝ)*(D:ℝ)*(m:ℝ))
      0 < q ∧ q ≤ 1/2 ∧ 0 < R ∧
        2*(D:ℝ)/(q*(R:ℝ)) ≤ q^D/2 ∧ Real.exp (-ε*L) ≤ q^D/2 := by
  have log2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / Real.log 2
  have hc : 0 < c := by positivity
  let A : ℝ := |Real.log 400| + |Real.log c| + 5
  let B : ℝ := |Real.log 4| + |Real.log c| + 1
  let K : ℝ := B + (c+1)*A + |Real.log 2|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hlog : ∀ᶠ L : ℝ in atTop, Real.log L ≤ L^(1/8:ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).bound
      (by norm_num : (0:ℝ) < 1), eventually_ge_atTop (1:ℝ)] with L h hL
    have hn : 0 ≤ L^(1/8:ℝ) := Real.rpow_nonneg (by positivity) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL),
      abs_of_nonneg hn, one_mul] at h
    exact h
  have hpow1 : ∀ᶠ L : ℝ in atTop, K ≤ L^(1/8:ℝ) :=
    (_root_.tendsto_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).eventually (eventually_ge_atTop K)
  have hpow2 : ∀ᶠ L : ℝ in atTop, K/ε ≤ L^(3/8:ℝ) :=
    (_root_.tendsto_rpow_atTop (by norm_num : 0 < (3/8:ℝ))).eventually
      (eventually_ge_atTop (K/ε))
  filter_upwards [hlog,hpow1,hpow2,eventually_ge_atTop (1:ℝ)] with L hl hp1 hp2 hL
  intro D m hD hDL hm hmL
  dsimp only
  let u := L^(1/8:ℝ)
  let v := Real.sqrt L
  let w := L^(5/8:ℝ)
  let d := ⌈v⌉₊
  let R := ⌈Real.exp (L^(3/4:ℝ))⌉₊
  let Q : ℝ := 100*(d:ℝ)*(D:ℝ)*(m:ℝ)
  change 0 < 1/Q ∧ 1/Q ≤ 1/2 ∧ 0 < R ∧ _
  have lpos : 0 < L := by linarith
  have u1 : 1 ≤ u := Real.one_le_rpow hL (by norm_num)
  have v1 : 1 ≤ v := by
    simpa [v] using Real.sqrt_le_sqrt hL
  have uv : u ≤ v := by
    dsimp [u,v]
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have wEq : w = u*v := by
    dsimp [w,u,v]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add lpos]
    (congr 1; norm_num)
  have uw : u ≤ w := by rw [wEq]; simpa using mul_le_mul_of_nonneg_left v1 (by positivity : 0 ≤ u)
  have vw : v ≤ w := by rw [wEq]; simpa using mul_le_mul_of_nonneg_right u1 (by positivity : 0 ≤ v)
  have d1 : (1:ℝ) ≤ d := v1.trans (Nat.le_ceil v)
  have dv : (d:ℝ) ≤ 2*L := by
    have dv' := Nat.ceil_lt_add_one (by positivity : 0 ≤ v)
    have vv : v ≤ L := by
      dsimp [v]
      rw [Real.sqrt_eq_rpow]
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1/2:ℝ) ≤ 1 by norm_num)
    linarith
  have dpos : (0:ℝ) < d := by linarith
  have Dpos : (0:ℝ) < D := by exact_mod_cast hD
  have D1 : (1:ℝ) ≤ D := by exact_mod_cast hD
  have m2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have mpos : (0:ℝ) < m := by linarith
  have Q2 : 2 ≤ Q := by
    dsimp [Q]
    calc
      2 ≤ 100 * (1:ℝ) * 1 * 2 := by norm_num
      _ ≤ _ := by gcongr
  have Qpos : 0 < Q := by linarith
  have dLog : Real.log (d:ℝ) ≤ Real.log 2 + Real.log L := by
    have z := Real.log_le_log dpos dv
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) lpos.ne'] at z
    exact z
  have Dcu : (D:ℝ) ≤ c*u := by
    have h := div_le_div_of_nonneg_right hl log2.le
    exact hDL.trans (by simpa [u,c,div_eq_mul_inv,mul_comm] using h)
  have DL : (D:ℝ) ≤ c*L := by
    have h : u ≤ L := by
      dsimp [u]
      simpa using Real.rpow_le_rpow_of_exponent_le hL (show (1/8:ℝ) ≤ 1 by norm_num)
    exact Dcu.trans (mul_le_mul_of_nonneg_left h hc.le)
  have DLog : Real.log (D:ℝ) ≤ Real.log c + Real.log L := by
    have z := Real.log_le_log Dpos DL
    rw [Real.log_mul hc.ne' lpos.ne'] at z
    exact z
  have logQ : Real.log Q ≤ A*v := by
    dsimp [Q]
    rw [Real.log_mul (by positivity : 100*(d:ℝ)*D ≠ 0) mpos.ne',
        Real.log_mul (by positivity : 100*(d:ℝ) ≠ 0) Dpos.ne',
        Real.log_mul (by norm_num : (100:ℝ) ≠ 0) dpos.ne']
    have h1 := mul_le_mul_of_nonneg_left v1 (abs_nonneg (Real.log 400))
    have h2 := mul_le_mul_of_nonneg_left v1 (abs_nonneg (Real.log c))
    have h3 : Real.log 100 + Real.log 2 ≤ |Real.log 400| := by
      rw [← Real.log_mul (by norm_num : (100:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0)]
      exact (Real.log_le_log (by norm_num) (by norm_num)).trans (le_abs_self _)
    dsimp [A]
    nlinarith only [dLog,DLog,hmL,hl,uv,h1,h2,h3,le_abs_self (Real.log c),v1]
  have logD4 : Real.log (4*(D:ℝ)) ≤ B*w := by
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) Dpos.ne']
    have w1 := u1.trans uw
    have h1 := mul_le_mul_of_nonneg_left w1 (abs_nonneg (Real.log 4))
    have h2 := mul_le_mul_of_nonneg_left w1 (abs_nonneg (Real.log c))
    dsimp [B]
    nlinarith only [DLog,hl,uw,h1,h2,le_abs_self (Real.log 4),le_abs_self (Real.log c)]
  have main : ((D:ℝ)+1)*Real.log Q ≤ (c+1)*A*w := by
    have dU : (D:ℝ)+1 ≤ (c+1)*u := by
      calc
        _ ≤ c*u+u := add_le_add Dcu u1
        _ = _ := by ring
    calc
      _ ≤ ((D:ℝ)+1)*(A*v) := mul_le_mul_of_nonneg_left logQ (by positivity)
      _ ≤ ((c+1)*u)*(A*v) := mul_le_mul_of_nonneg_right dU (by positivity)
      _ = _ := by rw [wEq]; ring
  have kw1 : K*w ≤ L^(3/4:ℝ) := by
    calc
      _ ≤ u*w := mul_le_mul_of_nonneg_right hp1 (by positivity)
      _ = _ := by dsimp [u,w]; rw [← Real.rpow_add lpos]; (congr 1; norm_num)
  have kw2 : K*w ≤ ε*L := by
    have z := (div_le_iff₀ hε).mp hp2
    calc
      _ ≤ (L^(3/8:ℝ)*ε)*w := mul_le_mul_of_nonneg_right z (by positivity)
      _ = _ := by
        dsimp [w]
        rw [mul_comm _ ε,mul_assoc,← Real.rpow_add lpos]
        norm_num
  have Rexp : Real.exp (L^(3/4:ℝ)) ≤ (R:ℝ) := Nat.le_ceil _
  have Rpos : (0:ℝ) < R := (Real.exp_pos _).trans_le Rexp
  have cut : Real.log (4*(D:ℝ)) + ((D:ℝ)+1)*Real.log Q ≤ Real.log (R:ℝ) := by
    have lr := Real.log_le_log (Real.exp_pos _) Rexp
    rw [Real.log_exp] at lr
    have h := add_le_add logD4 main
    have z : B*w+(c+1)*A*w ≤ K*w := by
      dsimp [K]; nlinarith only [mul_nonneg (abs_nonneg (Real.log 2)) (show 0 ≤ w by positivity)]
    exact h.trans (z.trans (kw1.trans lr))
  have mass : Real.log 2 + (D:ℝ)*Real.log Q ≤ ε*L := by
    have h := Real.log_nonneg (show 1 ≤ Q by linarith)
    have b : Real.log 2 ≤ |Real.log 2| * w := by
      refine (le_abs_self (Real.log 2)).trans ?_
      simpa only [mul_one] using
        (mul_le_mul_of_nonneg_left (u1.trans uw) (abs_nonneg (Real.log 2)))
    have z : |Real.log 2| * w+(c+1)*A*w ≤ K*w := by
      dsimp [K]; nlinarith only [mul_nonneg hB (show 0 ≤ w by positivity)]
    apply le_trans _ kw2
    apply le_trans _ z
    linarith only [b,main,h]
  exact ⟨by positivity, (div_le_div_iff₀ Qpos (by norm_num)).mpr (by linarith),
    by exact_mod_cast Rpos, alignment_budget_of_logs D Q R L ε hD Qpos Rpos cut mass⟩

end PSCC

