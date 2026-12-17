import PSCCTreeSpecialized
import PSCCTreeRootLaw

namespace PSCC
open Filter
open scoped Topology

theorem paper_root_length_lower_eventually (K eta : ℝ)
    (he : 0 < eta) (hK : eta ≤ K) :
    ∀ᶠ n : ℝ in atTop,
      Real.log n/(200*(1+Real.log (K/eta))) ≤ (paperRootLength n K eta:ℝ) := by
  let b := Real.log (K/eta)
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using hK))
  have g : 0 < 100*(1+b) := by positivity
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (200*(1+b)))] with n hn
  have q : 2 ≤ Real.log n/(100*(1+b)) := (le_div_iff₀ g).mpr (by linarith)
  have h := Nat.lt_floor_add_one (Real.log n/(100*(1+b)))
  change Real.log n/(200*(1+b)) ≤ (⌊Real.log n/(100*(1+b))⌋₊:ℝ)
  rw [show (200*(1+b):ℝ) = (100*(1+b))*2 by ring, ← div_div]
  linarith only [q,h]

theorem paper_tree_depth_eventually (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∀ᶠ n : ℝ in atTop, ∃ D : ℕ, 0 < D ∧ c*Real.log n/2 < (2:ℝ)^D ∧
      (2:ℝ)^D ≤ c*Real.log n ∧ (D:ℝ) ≤ Real.log (Real.log n)/Real.log 2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (2/c))] with n hn
  have hn' : 2 ≤ c*Real.log n := by
    have hh := (div_le_iff₀ hc).mp hn
    linarith only [hh]
  obtain ⟨D, hl, hu⟩ := paper_tree_dyadic_depth (c*Real.log n) (by linarith)
  have hd : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    rw [hz,pow_zero] at hl
    linarith
  have hL : 0 ≤ Real.log n := (div_nonneg (by norm_num) hc.le).trans hn
  have hpow : (2:ℝ)^D ≤ Real.log n := hu.trans
    ((mul_le_mul_of_nonneg_right hc1 hL).trans_eq (one_mul _))
  have hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) D) hpow
  rw [Real.log_pow] at hlog
  exact ⟨D,hd,hl,hu,(le_div_iff₀ (Real.log_pos (by norm_num))).mpr hlog⟩

/-- Two lists have a total size proportional to the square root of the input
    cardinality once the product of window counts is comparable to that scale. -/
theorem placement_two_list_numeric (n M gamma R B : ℝ) (hn : 0 < n)
    (hg : 0 < gamma) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hMl : gamma*Real.sqrt n ≤ M) (hMu : M ≤ 2*gamma*Real.sqrt n) :
    R*M + (n/M)*B ≤ (2*gamma*R + B/gamma)*Real.sqrt n := by
  have s0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  have M0 : 0 < M := (mul_pos hg s0).trans_le hMl
  have hdiv : n/M ≤ Real.sqrt n/gamma := by
    apply (div_le_div_iff₀ M0 hg).mpr
    calc
      _ = Real.sqrt n*(gamma*Real.sqrt n) := by
        calc
          _ = (Real.sqrt n)^2*gamma := by rw [Real.sq_sqrt hn.le]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMl s0.le
  calc
    _ ≤ R*(2*gamma*Real.sqrt n) + Real.sqrt n/gamma*B :=
      add_le_add (mul_le_mul_of_nonneg_left hMu hR) (mul_le_mul_of_nonneg_right hdiv hB)
    _ = _ := by ring

noncomputable def paperPlacementSizeConstant (K eta c : ℝ) (P : ℕ) : ℝ :=
  let gamma := eta^(3/2:ℝ)
  let R := 2/(100*(1+Real.log (K/eta))*c)+4*(P:ℝ)
  let B := Real.exp (4/100)*(K+2/(1-2*Real.exp (-2)))
  2*gamma*R+B/gamma

theorem paper_placement_two_list_size (K eta c n M : ℝ) (P D : ℕ)
    (hn : 1 ≤ n) (he : 0 < eta) (hK : eta ≤ K) (hc : 0 < c)
    (hH : c*Real.log n/2 < (2:ℝ)^D)
    (hMl : eta^(3/2:ℝ)*Real.sqrt n ≤ M)
    (hMu : M ≤ 2*eta^(3/2:ℝ)*Real.sqrt n) :
    ((paperRootLength n K eta:ℝ)/(2:ℝ)^D+4*(P:ℝ))*M +
      Real.exp (4/100)*n/M*(K+2/(1-2*Real.exp (-2))) ≤
        paperPlacementSizeConstant K eta c P*Real.sqrt n := by
  let gamma := eta^(3/2:ℝ)
  let R := 2/(100*(1+Real.log (K/eta))*c)+4*(P:ℝ)
  let B := Real.exp (4/100)*(K+2/(1-2*Real.exp (-2)))
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have K0 : 0 < K := he.trans_le hK
  have hg : 0 < gamma := Real.rpow_pos_of_pos he _
  have M0 : 0 < M := (mul_pos hg (Real.sqrt_pos.2 hn0)).trans_le hMl
  have hb : 0 ≤ Real.log (K/eta) := Real.log_nonneg ((le_div_iff₀ he).mpr (by simpa using hK))
  have r0 : 0 ≤ R := by dsimp [R]; positivity
  have e0 : 0 < 1-2*Real.exp (-2) := by
    have ep : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have h := (div_lt_iff₀ (Real.exp_pos (2:ℝ))).mpr (by linarith only [ep] : 2 < 1*Real.exp 2)
    linarith
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have hr := paper_root_length_per_window n K eta c D (Real.log_nonneg hn) he hK hc hH
  change _ ≤ (2*gamma*R+B/gamma)*Real.sqrt n
  calc
    _ ≤ R*M + (n/M)*B := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (add_le_add_right hr _) M0.le
      · dsimp [B]
        ring_nf
        exact le_rfl
    _ ≤ _ := placement_two_list_numeric n M gamma R B hn0 hg r0 B0 hMl hMu

end PSCC

