import PSCCPlacement
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PSCC
open Finset

noncomputable def paperRootLength (n K eta : ℝ) : ℕ :=
  ⌊Real.log n / (100*(1+Real.log (K/eta)))⌋₊

theorem paper_root_pool_budget (n K eta X : ℝ)
    (hn : 0 < n) (hL : 100 ≤ Real.log n)
    (he : 0 < eta) (hK : eta ≤ K) (hX : n^(98/100:ℝ) ≤ X) :
    n^(95/100:ℝ) ≤ X*(eta/K)^(paperRootLength n K eta)/4 := by
  let L := Real.log n
  let b := Real.log (K/eta)
  let k := paperRootLength n K eta
  have K0 : 0 < K := he.trans_le hK
  have a0 : 0 < eta/K := div_pos he K0
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using hK))
  have hk : (k:ℝ) ≤ L/(100*(1+b)) :=
    Nat.floor_le (by exact div_nonneg (by linarith only [hL]) (by positivity))
  have hk' : (k:ℝ)*(100*(1+b)) ≤ L :=
    (le_div_iff₀ (by positivity)).mp hk
  have hkb : (k:ℝ)*b ≤ L/100 := by
    nlinarith only [hk', Nat.cast_nonneg (α:=ℝ) k]
  have hform : (eta/K)^k = Real.exp (-(k:ℝ)*b) := by
    calc
      _ = Real.exp (Real.log (eta/K))^k := by rw [Real.exp_log a0]
      _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        dsimp [b]
        rw [Real.log_div K0.ne' he.ne',Real.log_div he.ne' K0.ne']
        ring
  have e4 : (4:ℝ) ≤ Real.exp (L/50) := by
    have e2 : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
    have eSq : (4:ℝ) ≤ Real.exp 2 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith only [e2]
    exact eSq.trans (Real.exp_le_exp.mpr (by linarith only [hL]))
  change _ ≤ X*(eta/K)^k/4
  rw [hform]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  calc
    _ ≤ Real.exp ((95/100:ℝ)*L)*Real.exp (L/50) := by
      rw [Real.rpow_def_of_pos hn]
      simpa only [L,mul_comm (Real.log n) (95/100:ℝ)] using
        (mul_le_mul_of_nonneg_left e4 (Real.exp_pos ((95/100:ℝ)*L)).le)
    _ = Real.exp ((97/100:ℝ)*L) := by rw [←Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((98/100:ℝ)*L + -(k:ℝ)*b) := by
      apply Real.exp_le_exp.mpr
      linarith only [hkb]
    _ ≤ X*Real.exp (-(k:ℝ)*b) := by
      rw [Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [Real.rpow_def_of_pos hn, mul_comm (Real.log n) (98/100:ℝ), L] using hX

theorem paper_root_length_per_window (n K eta c : ℝ) (D : ℕ)
    (hL : 0 ≤ Real.log n) (he : 0 < eta) (hK : eta ≤ K) (hc : 0 < c)
    (hH : c*Real.log n/2 < (2:ℝ)^D) :
    (paperRootLength n K eta : ℝ)/(2:ℝ)^D ≤
      2/(100*(1+Real.log (K/eta))*c) := by
  let b := Real.log (K/eta)
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using hK))
  have g : 0 < 100*(1+b) := by positivity
  have hk : (paperRootLength n K eta : ℝ) ≤ Real.log n/(100*(1+b)) :=
    Nat.floor_le (div_nonneg hL g.le)
  change _ ≤ 2/(100*(1+b)*c)
  apply (div_le_div_iff₀ (by positivity) (mul_pos g hc)).mpr
  have hl := (le_div_iff₀ g).mp hk
  calc
    _ = (paperRootLength n K eta : ℝ)*(100*(1+b))*c := by ring
    _ ≤ Real.log n*c := mul_le_mul_of_nonneg_right hl hc.le
    _ ≤ _ := by linarith only [hH]


/-- The conditioned draw weights each pattern by its number of feasible root
    translates; its law is normalized and every supported root pool is large. -/
theorem paper_root_pattern_law (C A X D : Family) (n K eta : ℝ)
    (hn : 0 < n) (hL : 100 ≤ Real.log n)
    (he : 0 < eta) (hK : eta ≤ K)
    (hC : C.Nonempty) (hc : (C.card:ℝ) ≤ n)
    (hden : (D.card:ℝ)*(eta/K) ≤ C.card)
    (hX : n^(98/100:ℝ) ≤ (X.card:ℝ))
    (hd : ∀ c ∈ C, ∀ x ∈ X, c-x ∈ D) :
    let k := paperRootLength n K eta
    let m := (X.card:ℝ)*(eta/K)^k/4
    let G := (univ : Finset (Fin k → ↥D)).filter
      (fun T => m ≤ ((fibre C X D T).card : ℝ))
    let F (T : Fin k → ↥D) := ((fibre C X D T).card : ℝ)
    let W := ∑ T ∈ G, F T
    let w (T : Fin k → ↥D) := F T/W
    0 < W ∧ (∀ T ∈ G, 0 ≤ w T) ∧ (∑ T ∈ G, w T) = 1 ∧
      (∀ T ∈ G, n^(95/100:ℝ) ≤ F T) ∧
      (∀ s : ℤ, eta*n ≤ reps C A s →
        (∑ T ∈ G, w T*(cost C A X D {s} T/F T)) ≤
          (4/3:ℝ)*Real.exp (-eta*(k:ℝ))) := by
  classical
  intro k m G F W w
  have K0 : 0 < K := he.trans_le hK
  have X0 : 0 < (X.card:ℝ) := (Real.rpow_pos_of_pos hn _).trans_le hX
  have hx : X.Nonempty := card_pos.mp (by exact_mod_cast X0)
  have C0 : 0 < (C.card:ℝ) := by exact_mod_cast card_pos.mpr hC
  have mpool : n^(95/100:ℝ) ≤ m := paper_root_pool_budget n K eta X.card hn hL he hK hX
  have m0 : 0 < m := (Real.rpow_pos_of_pos hn _).trans_le mpool
  have budget : (D.card:ℝ)^k*m ≤ (X.card:ℝ)*(C.card:ℝ)^k/4 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (D.card:ℝ)*(eta/K)) hden k
    rw [mul_pow] at h
    dsimp only [m]
    calc
      _ = ((D.card:ℝ)^k*(eta/K)^k)*((X.card:ℝ)/4) := by ring
      _ ≤ (C.card:ℝ)^k*((X.card:ℝ)/4) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = _ := by ring
  let H := (univ : Finset (Fin k → ↥D)).filter (fun T => ¬m ≤ F T)
  let total := (X.card:ℝ)*(C.card:ℝ)^k
  have total_pos : 0 < total := by dsimp [total]; positivity
  have Hmass : (∑ T ∈ H, F T) ≤ total/4 := by
    calc
      _ ≤ ∑ _T ∈ H, m := sum_le_sum (fun T hT => le_of_lt (lt_of_not_ge (mem_filter.mp hT).2))
      _ = (H.card : ℝ)*m := by simp
      _ ≤ (D.card : ℝ)^k*m := by
        apply mul_le_mul_of_nonneg_right _ m0.le
        have h := card_filter_le (univ : Finset (Fin k → ↥D)) (fun T => ¬m ≤ F T)
        have h' : H.card ≤ D.card^k := by
          simpa only [H, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
        exact_mod_cast h'
      _ ≤ total/4 := budget
  have mass : (∑ T, F T) = total := by
    dsimp [F,total]
    exact_mod_cast fibre_total C X D k hd
  have splitMass : W + ∑ T ∈ H, F T = total := by
    rw [←mass]
    exact sum_filter_add_sum_filter_not univ (fun T => m ≤ F T) F
  have W0 : 0 < W := by linarith only [Hmass,splitMass,total_pos]
  have support : ∀ T ∈ G, m ≤ F T := fun T hT => (mem_filter.mp hT).2
  refine ⟨W0,fun T _ => div_nonneg (Nat.cast_nonneg _) W0.le,?_,?_,?_⟩
  · dsimp [w]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self W0.ne'
  · exact fun T hT => mpool.trans (support T hT)
  · intro s pop
    have hsum : (∑ T ∈ G, w T*(cost C A X D {s} T/F T)) =
        (∑ T ∈ G, cost C A X D {s} T)/W := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      apply sum_congr rfl
      intro T hT
      have tp := m0.trans_le (support T hT)
      dsimp [w]
      field_simp [tp.ne',W0.ne']
      ring
    rw [hsum]
    exact root_pattern_conditioned_failure C A X D s k n eta m he hx hC hc m0.le pop hd budget

end PSCC

