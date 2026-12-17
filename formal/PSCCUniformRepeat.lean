import PSCCRepair
import PSCCPlacementBudget

namespace PSCC
open Finset MeasureTheory

noncomputable def paperUniformMiss (Delta : ℝ) : ℝ :=
  (Delta/2)/(400*(1+Real.log ((128/Delta^2)/(Delta/2))))

noncomputable def paperUniformRounds (Delta : ℝ) : ℕ := ⌈2/paperUniformMiss Delta⌉₊

theorem paper_uniform_rounds_budget (Delta : ℝ) (hd : 0 < Delta) (hd1 : Delta ≤ 1) :
    let z := Real.log (2/Delta)
    let g := paperUniformMiss Delta
    let m := paperUniformRounds Delta
    0 < g ∧ 2 ≤ g*(m:ℝ) ∧ (m:ℝ) ≤ 25000*z/Delta := by
  intro z g m
  let v : ℝ := 2/Delta
  let b := Real.log ((128/Delta^2)/(Delta/2))
  have v0 : 0 < v := by dsimp [v]; positivity
  have v2 : 2 ≤ v := (le_div_iff₀ hd).mpr (by linarith)
  have l2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have zlo : (1/2:ℝ) ≤ z := l2lo.trans (Real.log_le_log (by norm_num) v2)
  have bEq : b = 5*Real.log 2+3*z := by
    have H : (128/Delta^2)/(Delta/2) = (2:ℝ)^5*v^3 := by
      dsimp [v]; field_simp [hd.ne']; norm_num; ring
    dsimp only [b]
    rw [H,Real.log_mul (by positivity) (pow_pos v0 _).ne',Real.log_pow,Real.log_pow]
    norm_num; rfl
  have b0 : 0 ≤ b := by rw [bEq]; linarith only [l2lo,zlo]
  have b13 : b ≤ 13*z := by rw [bEq]; linarith only [zlo,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have gp : 0 < g := by change 0 < (Delta/2)/(400*(1+b)); positivity
  have hm : 2/g ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < 2/g+1 := Nat.ceil_lt_add_one (by positivity)
  have heq : 2/g = 1600*(1+b)/Delta := by
    change 2/((Delta/2)/(400*(1+b))) = _
    field_simp [hd.ne',show 1+b ≠ 0 by positivity]; ring
  refine ⟨gp,by simpa only [mul_comm] using (div_le_iff₀ gp).mp hm,?_⟩
  apply (le_div_iff₀ hd).mpr
  rw [heq] at hm'
  have H := mul_le_mul_of_nonneg_right hm'.le hd.le
  rw [add_mul,div_mul_cancel₀ _ hd.ne',one_mul] at H
  linarith only [H,b13,zlo,hd1]

theorem paper_uniform_repeat_numeric (n Delta C S : ℝ) (hn : 1 ≤ n)
    (hd : 0 < Delta) (hd1 : Delta ≤ 1) (hC : 0 ≤ C) (_hS : 0 ≤ S) (hSb : S ≤ 2*n/Delta) :
    let z := Real.log (2/Delta)
    let g := paperUniformMiss Delta
    let m := paperUniformRounds Delta
    (m:ℝ)*(C*Delta^(-5/2:ℝ)*z*Real.sqrt n)+2*S*(n^(-g))^m ≤
      25016*(C+1)*Delta^(-7/2:ℝ)*z^2*Real.sqrt n := by
  intro z g m
  obtain ⟨g0,gm,mb⟩ := paper_uniform_rounds_budget Delta hd hd1
  have n0 : 0 < n := by linarith
  have l0 := Real.log_nonneg hn
  have l2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have zlo : (1/2:ℝ) ≤ z := l2lo.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith)))
  have z0 : 0 ≤ z := by linarith
  have zsq : (1/4:ℝ) ≤ z^2 := by nlinarith only [zlo,sq_nonneg (z-1/2)]
  have sr1 : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt hn
  have hpow : (n^(-g))^m ≤ n^(-2:ℝ) := by
    rw [placement_numeric_rpow n n0,←Real.exp_nat_mul,placement_numeric_rpow n n0]
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right gm l0
    linarith only [hh]
  have hpow' : n^(-2:ℝ)= (n^2)⁻¹ := by
    rw [Real.rpow_neg n0.le,show (2:ℝ)=(2:ℕ) by norm_num,Real.rpow_natCast]
  have hD : Delta⁻¹ ≤ Delta^(-7/2:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have first : (m:ℝ)*(C*Delta^(-5/2:ℝ)*z*Real.sqrt n) ≤
      (25000*C)*Delta^(-7/2:ℝ)*z^2*Real.sqrt n := by
    calc
      _ ≤ (25000*z/Delta)*(C*Delta^(-5/2:ℝ)*z*Real.sqrt n) :=
        mul_le_mul_of_nonneg_right mb (by positivity)
      _ = _ := by
        have hprod : Delta⁻¹*Delta^(-5/2:ℝ)=Delta^(-7/2:ℝ) := by
          rw [← Real.rpow_neg_one,←Real.rpow_add hd,show (-1:ℝ)+ -5/2 = -7/2 by norm_num]
        linear_combination (25000*C*z^2*Real.sqrt n)*hprod
  have second : 2*S*(n^(-g))^m ≤ 16*Delta^(-7/2:ℝ)*z^2*Real.sqrt n := by
    calc
      _ ≤ 2*(2*n/Delta)*n^(-2:ℝ) := by gcongr
      _ = (4*Delta⁻¹)*n⁻¹ := by rw [hpow']; field_simp [n0.ne']; ring
      _ ≤ (4*Delta⁻¹)*1 := mul_le_mul_of_nonneg_left ((inv_le_one₀ n0).mpr hn) (by positivity)
      _ ≤ _ := by
        calc
          _ ≤ (4*Delta^(-7/2:ℝ))*1 := by gcongr
          _ ≤ ((16*z^2)*Delta^(-7/2:ℝ))*Real.sqrt n := by
            gcongr
            linarith only [zsq]
          _ = _ := by ring
  apply (add_le_add first second).trans
  calc
    _ = (25000*C+16)*Delta^(-7/2:ℝ)*z^2*Real.sqrt n := by ring
    _ ≤ _ := by gcongr; linarith


theorem paper_uniform_repeat_cover {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A S : Family) (B : Ω → Family) (n Delta C : ℝ)
    (hn : 1 ≤ n) (hd : 0 < Delta) (hd1 : Delta ≤ 1) (hC : 0 ≤ C)
    (hSb : (S.card:ℝ) ≤ 2*n/Delta)
    (sub : ∀ z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (cost : (∫ z, ((B z).card : ℝ) ∂μ) ≤ C*Delta^(-5/2:ℝ)*Real.log (2/Delta)*Real.sqrt n)
    (miss : ∀ s ∈ S, (∫ z, missIndicator (B z) s ∂μ) ≤ n^(-paperUniformMiss Delta)) :
    ∃ B' ⊆ A, (B'.card:ℝ) ≤ 25016*(C+1)*Delta^(-7/2:ℝ)*(Real.log (2/Delta))^2*Real.sqrt n ∧
      ∀ s ∈ S, CoversSum B' s := by
  obtain ⟨B',hb,hsize,hcover⟩ :=
    repeat_measured_cover_and_repair μ A S B _ _ (paperUniformRounds Delta) sub reps cost miss
  exact ⟨B',hb,hsize.trans (paper_uniform_repeat_numeric n Delta C S.card hn hd hd1 hC
    (Nat.cast_nonneg _) hSb),hcover⟩

theorem paper_uniform_log_absorption (delta : ℝ) (hd : 0 < delta) (hd1 : delta ≤ 1) :
    (Real.log (32/delta))^2 ≤ 96*delta^(-1/2:ℝ) := by
  let v : ℝ := 32/delta
  let w := v^(1/4:ℝ)
  have vp : 0 < v := by dsimp [v]; positivity
  have v1 : 1 ≤ v := (le_div_iff₀ hd).mpr (by linarith)
  have wp : 0 < w := Real.rpow_pos_of_pos vp _
  have logv : Real.log v = 4*Real.log w := by dsimp [w]; rw [Real.log_rpow vp]; ring
  have hlog : Real.log v ≤ 4*w := by
    rw [logv]
    linarith only [Real.log_le_sub_one_of_pos wp]
  have hw : w^2 = v^(1/2:ℝ) := by dsimp [w]; rw [← Real.rpow_natCast,← Real.rpow_mul vp.le]; norm_num
  have hs : (32:ℝ)^(1/2:ℝ) ≤ 6 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr (by norm_num)
  calc
    _ ≤ (4*w)^2 := pow_le_pow_left₀ (Real.log_nonneg v1) hlog 2
    _ = 16*v^(1/2:ℝ) := by rw [mul_pow,hw]; norm_num
    _ = 16*(32:ℝ)^(1/2:ℝ)*delta^(-1/2:ℝ) := by
      dsimp [v]
      rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (inv_nonneg.mpr hd.le),
        Real.inv_rpow hd.le,show (-1/2:ℝ)= -(1/2) by norm_num,Real.rpow_neg hd.le]
      ring
    _ ≤ _ := by
      calc
        _ ≤ 16*6*delta^(-1/2:ℝ) := by gcongr
        _ = _ := by ring

theorem paper_uniform_models_payment (n delta C J : ℝ) (_hn : 0 ≤ n)
    (hd : 0 < delta) (hd1 : delta ≤ 1) (hC : 0 ≤ C) (hJ : J ≤ 2/delta) :
    let Delta := delta/16
    J*(25016*(C+1)*Delta^(-7/2:ℝ)*(Real.log (2/Delta))^2*Real.sqrt n) ≤
      (2*25016*96*(16:ℝ)^(7/2:ℝ))*(C+1)*(delta^5)⁻¹*Real.sqrt n := by
  intro Delta
  have hp : 0 < Delta := by dsimp [Delta]; positivity
  have logEq : 2/Delta = 32/delta := by dsimp [Delta]; ring
  have dEq : Delta^(-7/2:ℝ)= (16:ℝ)^(7/2:ℝ)*delta^(-7/2:ℝ) := by
    dsimp [Delta]
    rw [div_eq_mul_inv,Real.mul_rpow hd.le (by norm_num),Real.inv_rpow (by norm_num)]
    rw [show (-7/2:ℝ)= -(7/2) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤16),inv_inv]
    ring
  have hpow : delta⁻¹*delta^(-7/2:ℝ)*delta^(-1/2:ℝ) = (delta^5)⁻¹ := by
    rw [← Real.rpow_neg_one,←Real.rpow_add hd,←Real.rpow_add hd,
      show (-1:ℝ)+ -7/2+ -1/2=-(5:ℝ) by norm_num,Real.rpow_neg hd.le]
    exact congrArg Inv.inv (Real.rpow_natCast delta 5)
  calc
    _ ≤ (2/delta)*(25016*(C+1)*Delta^(-7/2:ℝ)*(Real.log (2/Delta))^2*Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hJ (by positivity)
    _ ≤ (2/delta)*(25016*(C+1)*Delta^(-7/2:ℝ)*(96*delta^(-1/2:ℝ))*Real.sqrt n) := by
      rw [logEq]
      gcongr
      exact paper_uniform_log_absorption delta hd hd1
    _ = _ := by
      rw [dEq]
      linear_combination ((2*25016*96*(16:ℝ)^(7/2:ℝ))*(C+1)*Real.sqrt n)*hpow

end PSCC
