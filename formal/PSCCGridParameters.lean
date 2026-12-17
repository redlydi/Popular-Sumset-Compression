import PSCCGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PSCC
open Finset

/-- Balanced grid at a positive scale x, with the first coordinate
    rounded up to a multiple of the tree width H. -/
theorem balanced_grid (d : ℕ) (i₀ : Fin d) (H : ℕ) (H0 : 0 < H)
    (x c : ℝ) (xD : 2*(d:ℝ)+2 ≤ x) (c0 : 0 < c) (c1 : c ≤ 1)
    (large : (H:ℝ) ≤ c*x) (large2 : 2 ≤ c*x) :
    ∃ m : Fin d → ℕ, (∀ i, 2 ≤ m i ∧ (m i:ℝ) ≤ 4*x) ∧ H ∣ m i₀ ∧
      c*x^d ≤ ((∏ i, m i:ℕ):ℝ) ∧ ((∏ i, m i:ℕ):ℝ) ≤ 2*c*x^d := by
  classical
  have x0 : 0 < x := by linarith only [xD,Nat.cast_nonneg (α:=ℝ) d]
  have dp : 0 < d := i₀.isLt |> (Nat.zero_le i₀.val).trans_lt
  let k := ⌊x⌋₊
  let P : ℝ := (k:ℝ)^(d-1)
  have kx : (k:ℝ) ≤ x := Nat.floor_le x0.le
  have xk : x-1 ≤ (k:ℝ) := by have H := Nat.lt_floor_add_one x; linarith
  have k2 : 2 ≤ k := by
    have H : (1:ℝ) ≤ d := by exact_mod_cast dp
    exact_mod_cast (show (2:ℝ) ≤ (k:ℝ) by linarith)
  have P0 : 0 < P := pow_pos (Nat.cast_pos.mpr (by omega)) _
  have P_hi : P ≤ x^(d-1) := pow_le_pow_left₀ (Nat.cast_nonneg _) kx _
  have P_lo : x^(d-1)/2 ≤ P := by
    have u1 : (1:ℝ)/x ≤ 1 := (div_le_one x0).mpr (by linarith only [xD,Nat.cast_nonneg (α:=ℝ) d])
    let e := d-1
    have en : (e:ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le _ _)
    have H := one_add_mul_le_pow (a := -(1/x)) (by linarith only [u1]) e
    have HH : (e:ℝ)*(1/x) ≤ 1/2 := by
      rw [mul_one_div]
      exact (div_le_iff₀ x0).mpr (by linarith only [en,xD])
    have half : (1/2:ℝ) ≤ (1-1/x)^e := by
      change 1 + (e:ℝ)*(-(1/x)) ≤ (1-1/x)^e at H
      exact (by linarith only [HH] : (1/2:ℝ) ≤ 1+(e:ℝ)*(-(1/x))).trans H
    have hMul : x*(1-1/x) ≤ k := by
      rw [mul_sub,mul_one,mul_one_div_cancel x0.ne']; exact xk
    calc
      _ = x^e*(1/2) := by ring
      _ ≤ x^e*(1-1/x)^e := mul_le_mul_of_nonneg_left half (pow_nonneg x0.le _)
      _ = (x*(1-1/x))^e := (mul_pow _ _ _).symm
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg x0.le (sub_nonneg.mpr u1)) hMul _
  let target := c*x^d
  let r := target/((H:ℝ)*P)
  let m₀ := H*⌈r⌉₊
  let m (i : Fin d) := if i=i₀ then m₀ else k
  have Hpos : 0 < (H:ℝ) := Nat.cast_pos.mpr H0
  have rr : 0 < r := by unfold r target; positivity
  have HP : (H:ℝ)*P ≤ target := by
    have h := mul_le_mul large P_hi P0.le (mul_nonneg c0.le x0.le)
    have ee : d-1+1=d := by omega
    rw [show c*x*x^(d-1)=c*x^(d-1+1) by rw [pow_succ]; ring,ee] at h
    exact h
  have lower : target ≤ (m₀:ℝ)*P := by
    have h := (div_le_iff₀ (by positivity : 0 < (H:ℝ)*P)).mp (Nat.le_ceil r)
    simpa [r,m₀,mul_comm,mul_left_comm,mul_assoc] using h
  have upper : (m₀:ℝ)*P ≤ 2*target := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one rr.le).le (show 0 ≤ (H:ℝ)*P by positivity)
    have he : (r+1)*((H:ℝ)*P)=target+(H:ℝ)*P := by
      rw [add_mul,one_mul]; unfold r; field_simp [Hpos.ne',P0.ne']
    rw [he] at h
    have hin : (m₀:ℝ)*P = (⌈r⌉₊:ℝ)*((H:ℝ)*P) := by unfold m₀; push_cast; ring
    rw [hin]
    exact h.trans (by linarith only [HP])
  have mMin : (2:ℝ) ≤ m₀ := by
    apply (mul_le_mul_right P0).mp
    have h := mul_le_mul large2 P_hi P0.le (mul_nonneg c0.le x0.le)
    have ee : d-1+1=d := by omega
    rw [show c*x*x^(d-1)=c*x^(d-1+1) by rw [pow_succ]; ring,ee] at h
    exact h.trans lower
  have mMax : (m₀:ℝ) ≤ 4*x := by
    apply (mul_le_mul_right P0).mp
    have h := mul_le_mul_of_nonneg_left P_lo (show 0 ≤ 4*x by positivity)
    have ee : d-1+1=d := by omega
    rw [show 4*x*(x^(d-1)/2)=2*x^(d-1+1) by rw [pow_succ]; ring,ee] at h
    calc
      _ ≤ 2*target := upper
      _ = c*(2*x^d) := by unfold target; ring
      _ ≤ 1*(2*x^d) := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ ≤ _ := by rwa [one_mul]
  have prodEq : (((∏ i, m i):ℕ):ℝ) = (m₀:ℝ)*P := by
    rw [← mul_prod_erase _ _ (mem_univ i₀)]
    have he : ∏ i ∈ (univ : Finset (Fin d)).erase i₀,m i = k^(d-1) := by
      rw [show (∏ i ∈ (univ : Finset (Fin d)).erase i₀,m i) =
        ∏ _i ∈ (univ : Finset (Fin d)).erase i₀,k from prod_congr rfl
        (fun i hi => by simp [m,ne_of_mem_erase hi])]
      simp [card_erase_of_mem (mem_univ i₀)]
    rw [he]
    simp [m,P]
  refine ⟨m,?_,?_,?_,?_⟩
  · intro i
    by_cases h : i=i₀
    · simp [m,h]
      exact ⟨by exact_mod_cast mMin,mMax⟩
    · simp [m,h]
      exact ⟨k2,kx.trans (by linarith)⟩
  · exact ⟨⌈r⌉₊,by simp [m,m₀]⟩
  · simpa only [prodEq] using lower
  · rw [prodEq]
    rw [show 2*c*x^d=2*target by unfold target; ring]
    exact upper

end PSCC

namespace PSCC
open Finset Filter

/-- At fixed threshold the manuscript's exact grid side lengths exist,
    with total cells between c√n and 2c√n and bounded log side lengths. -/
theorem balanced_grid_eventually (c : ℝ) (c0 : 0 < c) (c1 : c ≤ 1) :
    ∀ᶠ L : ℝ in atTop, ∀ H : ℕ, 0 < H → (H:ℝ) ≤ L →
      let d := ⌈Real.sqrt L⌉₊
      ∃ (i₀ : Fin d) (m : Fin d → ℕ),
        (∀ i, 2 ≤ m i ∧ Real.log (m i) ≤ 2*Real.sqrt L) ∧ H ∣ m i₀ ∧
        c*Real.exp (L/2) ≤ ((∏ i, m i:ℕ):ℝ) ∧
        ((∏ i, m i:ℕ):ℝ) ≤ 2*c*Real.exp (L/2) := by
  have sqLim : Tendsto Real.sqrt atTop atTop := by
    rw [show Real.sqrt = (fun x : ℝ => x^(1/2:ℝ)) from funext Real.sqrt_eq_rpow]
    exact tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)
  have lim : Tendsto (fun L => Real.sqrt L/4) atTop atTop :=
    sqLim.atTop_div_const (by norm_num)
  have en := (Real.isLittleO_pow_exp_atTop (n:=2)).def (show 0 < c/16 by positivity)
  filter_upwards [lim.eventually en, eventually_ge_atTop (16:ℝ)] with L hg L16 H H0 hHL
  intro d
  let s := Real.sqrt L
  have L0 : 0 ≤ L := by linarith
  have eq : s^2=L := Real.sq_sqrt L0
  have s4 : 4 ≤ s := Real.le_sqrt (by norm_num) L0 |>.mpr (by norm_num; linarith)
  have s0 : 0 < s := by linarith
  have hs : s ≤ d := Nat.le_ceil s
  have hd : (d:ℝ) ≤ s+1 := (Nat.ceil_lt_add_one s0.le).le
  have dp : 0 < (d:ℝ) := s0.trans_le hs
  have d2 : (d:ℝ) ≤ 2*s := by linarith only [s4,hd]
  let x := Real.exp (L/(2*d))
  have x0 : 0 < x := Real.exp_pos _
  have E : L ≤ c*x := by
    have H₁ : s/4 ≤ L/(2*d) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left d2 (show 0 ≤ s/2 by positivity)
      nlinarith only [hh,eq]
    have H₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr H₁) c0.le
    change ‖(s/4)^2‖ ≤ c/16*‖Real.exp (s/4)‖ at hg
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hg
    have H₃ : L ≤ c*Real.exp (s/4) := by nlinarith only [hg,eq]
    exact H₃.trans H₂
  have Lx : L ≤ x := E.trans (mul_le_of_le_one_left x0.le c1)
  have s2 : 2*s+4 ≤ L := by nlinarith only [eq,s4,mul_nonneg (sub_nonneg.mpr s4) s0.le]
  have xD : 2*(d:ℝ)+2 ≤ x := (by linarith only [hd,s2] : 2*(d:ℝ)+2 ≤ L).trans Lx
  have i₀ : Fin d := ⟨0,Nat.cast_pos.mp dp⟩
  obtain ⟨m,mb,hH,lo,hi⟩ := balanced_grid d i₀ H H0 x c xD c0 c1
    (hHL.trans E) ((show (2:ℝ) ≤ L by linarith).trans E)
  have ex : x^d = Real.exp (L/2) := by
    unfold x
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp [dp.ne']
    ring
  refine ⟨i₀,m,?_,hH,?_,?_⟩
  · intro i
    have mp : 0 < (m i:ℝ) := Nat.cast_pos.mpr (by have := (mb i).1; omega)
    refine ⟨(mb i).1,(Real.log_le_log mp (mb i).2).trans ?_⟩
    rw [Real.log_mul (by norm_num) x0.ne']
    change Real.log 4 + Real.log (Real.exp (L/(2*d))) ≤ 2*s
    rw [Real.log_exp]
    have lhs : L/(2*d) ≤ s/2 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left hs s0.le
      nlinarith only [hh,eq]
    have ll := Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)
    linarith only [lhs,ll,s4]
  · simpa only [ex] using lo
  · simpa only [ex] using hi

end PSCC
