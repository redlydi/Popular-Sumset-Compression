import PSCCFixedProof

namespace PSCC
open Finset

/-- The factor left by the last logarithms is uniformly bounded. -/
theorem inverse_threshold_log_sq_absorb (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    δ^(1/2:ℝ)*(Real.log (16/δ))^2 ≤ 64 := by
  let x := 16/δ
  have x0 : 0 < x := by unfold x; positivity
  have x1 : 1 ≤ x := (le_div_iff₀ δ0).mpr (by linarith)
  have a0 : 0 < x^(1/4:ℝ) := Real.rpow_pos_of_pos x0 _
  have logUpper := Real.log_le_self a0.le
  rw [Real.log_rpow x0] at logUpper
  have L : Real.log x ≤ 4*x^(1/4:ℝ) := by linarith only [logUpper]
  have sq := pow_le_pow_left₀ (Real.log_nonneg x1) L 2
  have h : (4*x^(1/4:ℝ))^2 = 16*x^(1/2:ℝ) := by
    rw [mul_pow,← Real.rpow_mul_natCast x0.le]
    norm_num
  rw [h] at sq
  refine (mul_le_mul_of_nonneg_left sq (Real.rpow_nonneg δ0.le _)).trans_eq ?_
  unfold x
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 16) δ0.le]
  have e : (16:ℝ)^(1/2:ℝ)=4 := by rw [← Real.sqrt_eq_rpow,show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [e]
  field_simp [(Real.rpow_pos_of_pos δ0 (1/2:ℝ)).ne']
  ring

/-- Numeric placement cost with the stronger target-neighborhood bound
    2n/Δ, separated from K=128/Δ² used by the pattern lemma. -/
theorem uniform_placement_size_constant (Δ : ℝ) (Δ0 : 0 < Δ) (Δ1 : Δ ≤ 1)
    (hp : (paperP₀ (128/Δ^2) (Δ/2):ℝ) ≤ 2000000*Δ^(-4:ℝ)*Real.log (2/Δ)) :
    let K := 128/Δ^2
    let η := Δ/2
    let c := paperDepthC K η
    let P := paperP₀ K η
    let z := Real.log (2/Δ)
    let g := η^(3/2:ℝ)
    let R := 2/(100*(1+Real.log (K/η))*c)+4*(P:ℝ)
    2*g*R + Real.exp (1/25)*(2/Δ+2/(1-2*Real.exp (-2)))/g ≤
      50000000*Δ^(-5/2:ℝ)*z := by
  intro K η c P z g R
  let b := Real.log (K/η)
  have η0 : 0 < η := by unfold η; positivity
  have K0 : 0 < K := by unfold K; positivity
  have etaK : η ≤ K := by
    have H : K ≥ 128 := by
      unfold K
      exact (le_div_iff₀ (sq_pos_of_pos Δ0)).mpr
        (by nlinarith only [pow_le_pow_left₀ Δ0.le Δ1 2])
    dsimp [η]; linarith only [H,Δ1]
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ η0).mpr (by simpa using etaK))
  have bEq : Real.log (η/K)⁻¹ = b := by congr 1; field_simp
  have log2 : (1/2:ℝ) ≤ Real.log 2 := by
    have H := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num)
    rw [show (1/2:ℝ) = (2:ℝ)⁻¹ by norm_num,Real.log_inv] at H
    linarith only [H]
  have zLo : 1/2 ≤ z := log2.trans (Real.log_le_log (by norm_num)
    ((le_div_iff₀ Δ0).mpr (by linarith only [Δ1])))
  have z0 : 0 ≤ z := by linarith
  have cpos := (paperDepthC_pos_le_one K η (by
    unfold K
    exact (le_div_iff₀ (sq_pos_of_pos Δ0)).mpr (by
      nlinarith only [pow_le_pow_left₀ Δ0.le Δ1 2])) η0 (by unfold η; linarith)).1
  let A := Real.log 4 + 2*Real.log 8+1
  have A0 : 0 ≤ A := by
    have h₄ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have h₈ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    unfold A
    linarith
  have Ahi : A ≤ 21 := by
    unfold A
    have h₄ := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
    have h₈ := Real.log_le_self (by norm_num : (0:ℝ) ≤ 8)
    linarith
  have Rhi : R ≤ 42+12*(P:ℝ) := by
    have he : c = 1/(100*(A+4*(P:ℝ)*b)) := by
      unfold c paperDepthC A
      rw [bEq]
      congr 1
      unfold P
      ring
    have oneb : 0 < 1+b := by linarith
    have hp0 : 0 ≤ (P:ℝ) := Nat.cast_nonneg _
    have ha : 0 < A+4*(P:ℝ)*b := by
      have hh : 1 ≤ A := by
        have h₄ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
        have h₈ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
        unfold A; linarith
      nlinarith only [hh,mul_nonneg hp0 b0]
    unfold R
    rw [he,show Real.log (K/η)=b from rfl]
    have eq : 2/(100*(1+b)*(1/(100*(A+4*(P:ℝ)*b)))) =
        2*(A+4*(P:ℝ)*b)/(1+b) := by
      field_simp [oneb.ne',ha.ne']; ring
    rw [eq]
    have hh : 2*(A+4*(P:ℝ)*b)/(1+b) ≤ 42+8*(P:ℝ) := by
      apply (div_le_iff₀ oneb).mpr
      nlinarith only [Ahi,b0,hp0]
    linarith only [hh]
  let Z := Δ^(-5/2:ℝ)
  have Z0 : 0 ≤ Z := Real.rpow_nonneg Δ0.le _
  have Z1 : 1 ≤ Z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos Δ0 Δ1 (by norm_num)
  have gp : 0 < g := Real.rpow_pos_of_pos η0 _
  have gBound : g ≤ Δ^(3/2:ℝ) := Real.rpow_le_rpow η0.le (by unfold η; linarith) (by norm_num)
  have gZ : g ≤ Z := gBound.trans (Real.rpow_le_rpow_of_exponent_ge Δ0 Δ1 (by norm_num))
  have Zmul : Δ^(3/2:ℝ)*Δ^(-4:ℝ)=Z := by
    unfold Z
    rw [← Real.rpow_add Δ0]
    norm_num
  have pg : g*(P:ℝ) ≤ 2000000*Z*z := by
    calc
      _ ≤ Δ^(3/2:ℝ)*(2000000*Δ^(-4:ℝ)*z) :=
        mul_le_mul gBound hp (Nat.cast_nonneg _) (Real.rpow_nonneg Δ0.le _)
      _ = 2000000*(Δ^(3/2:ℝ)*Δ^(-4:ℝ))*z := by ring
      _ = _ := by rw [Zmul]
  have first : 2*g*R ≤ 48000168*Z*z := by
    have hh := mul_le_mul_of_nonneg_left Rhi (show 0 ≤ 2*g by positivity)
    have hz := mul_le_mul_of_nonneg_left zLo Z0
    nlinarith only [hh,pg,gZ,hz]
  have ee : 2*Real.exp (-2) ≤ 2/3 := by
    have h := Real.add_one_le_exp (2:ℝ)
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [h])
  have denom : 0 < 1-2*Real.exp (-2) := by linarith
  have frac : 2/(1-2*Real.exp (-2)) ≤ 6 := (div_le_iff₀ denom).mpr (by linarith)
  have exp2 : Real.exp (1/25) ≤ 2 := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
    exact Real.exp_le_exp.mpr (by linarith)
  have top : Real.exp (1/25)*(2/Δ+2/(1-2*Real.exp (-2))) ≤ 16/Δ := by
    have eq : 6 ≤ 6/Δ := (le_div_iff₀ Δ0).mpr (by linarith)
    have hh : 2/Δ+2/(1-2*Real.exp (-2)) ≤ 8/Δ := by
      linarith only [frac,eq,show (8:ℝ)/Δ=2/Δ+6/Δ by ring]
    exact (mul_le_mul exp2 hh (by positivity) (by norm_num)).trans_eq (by ring)
  have invg : g⁻¹ ≤ 4*Δ^(-3/2:ℝ) := by
    unfold g η
    rw [Real.div_rpow Δ0.le (by norm_num)]
    rw [inv_div, div_eq_mul_inv, ← Real.rpow_neg Δ0.le]
    have H : (2:ℝ)^(3/2:ℝ) ≤ 4 := by
      have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (3/2:ℝ) ≤ (2:ℕ))
      norm_num [Real.rpow_natCast] at h ⊢
      exact h
    rw [neg_div]
    exact mul_le_mul_of_nonneg_right H (Real.rpow_nonneg Δ0.le _)
  have finalExp : Δ⁻¹*Δ^(-3/2:ℝ) = Z := by
    unfold Z
    rw [← Real.rpow_neg_one,← Real.rpow_add Δ0]
    norm_num
  have last : Real.exp (1/25)*(2/Δ+2/(1-2*Real.exp (-2)))/g ≤ 128*Z*z := by
    calc
      _ ≤ (16/Δ)*g⁻¹ := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right top (inv_nonneg.mpr gp.le)
      _ ≤ (16/Δ)*(4*Δ^(-3/2:ℝ)) := mul_le_mul_of_nonneg_left invg (by positivity)
      _ = 64*Z := by rw [div_eq_mul_inv]; calc
        _ = 64*(Δ⁻¹*Δ^(-3/2:ℝ)) := by ring
        _ = _ := by rw [finalExp]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left zLo Z0]
  change 2*g*R + Real.exp (1/25)*(2/Δ+2/(1-2*Real.exp (-2)))/g ≤ 50000000*Z*z
  calc
    _ ≤ 48000168*Z*z + 128*Z*z := add_le_add first last
    _ = 48000296*(Z*z) := by ring
    _ ≤ 50000000*Z*z := (mul_le_mul_of_nonneg_right (by norm_num : (48000296:ℝ) ≤ 50000000) (mul_nonneg Z0 z0)).trans_eq (by ring)

end PSCC
