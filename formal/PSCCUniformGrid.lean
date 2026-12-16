import PSCCGridParameters
import PSCCPlacementBudget
import PSCCTreeRootLaw

namespace PSCC
open Finset Filter

theorem uniform_balanced_grid_eventually :
    ∀ᶠ L : ℝ in atTop, ∀ (Delta : ℝ) (H : ℕ), L^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      0 < H → (H:ℝ) ≤ L →
      let c := (Delta/2)^(3/2:ℝ)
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
  have en := (Real.isLittleO_pow_exp_atTop (n:=4)).def (by norm_num : (0:ℝ)<1/1024)
  filter_upwards [lim.eventually en, eventually_ge_atTop (16:ℝ)] with L hg L16 Delta H hl hDelta H0 hHL
  intro c d
  have L1 : 1 ≤ L := by linarith
  have Lp : 0 < L := by linarith
  have hp : 0 < Delta := (Real.rpow_pos_of_pos Lp _).trans_le hl
  have eta0 : 0 < Delta/2 := by positivity
  have eta1 : Delta/2 ≤ 1 := by linarith
  have c0 : 0 < c := Real.rpow_pos_of_pos eta0 _
  have c1 : c ≤ 1 := by
    change (Delta/2)^(3/2:ℝ) ≤ 1
    simpa only [Real.one_rpow] using Real.rpow_le_rpow eta0.le eta1 (by norm_num : (0:ℝ)≤3/2)
  have hc : 1/(4*L) ≤ c := by
    have H := pow_le_pow_left₀ (by positivity : 0 ≤ L^(-2/17:ℝ)) hl 2
    have rpowE : (L^(-2/17:ℝ))^2 = L^(-4/17:ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul Lp.le]; norm_num
    calc
      _ = L^(-1:ℝ)/4 := by rw [Real.rpow_neg_one]; ring
      _ ≤ L^(-4/17:ℝ)/4 := div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le L1 (by norm_num : (-1:ℝ)≤ -4/17)) (by norm_num)
      _ ≤ (Delta/2)^2 := by rw [rpowE] at H; rw [div_pow]; norm_num; linarith
      _ ≤ c := by
        change (Delta/2)^2 ≤ (Delta/2)^(3/2:ℝ)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge eta0 eta1 (by norm_num)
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
    change ‖(s/4)^4‖ ≤ (1/1024:ℝ)*‖Real.exp (s/4)‖ at hg
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (s/4)^4),Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at hg
    have hs4 : s^4=L^2 := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,eq]
    have H₃ : 4*L^2 ≤ Real.exp (s/4) := by nlinarith only [hg,hs4]
    have H₄ : L ≤ c*Real.exp (s/4) := by
      calc
        _ = (1/(4*L))*(4*L^2) := by field_simp [Lp.ne']; ring
        _ ≤ _ := mul_le_mul hc H₃ (by positivity) c0.le
    exact H₄.trans H₂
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



theorem uniform_root_miss_eventually :
    ∀ᶠ n : ℝ in atTop, ∀ Delta : ℝ,
      (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      let eta := Delta/2
      let K := 128/Delta^2
      let b := Real.log (K/eta)
      let k := paperRootLength n K eta
      let g := eta/(400*(1+b))
      0 < g ∧ Real.log n/(200*(1+b)) ≤ (k:ℝ) ∧
        n^(-1/5:ℝ)+(8/3:ℝ)*Real.exp (-eta*(k:ℝ)) ≤ n^(-g) := by
  let bound := 21600*max 1 (Real.log (11/3))
  have hs := Real.tendsto_log_atTop.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop bound)
  have hl := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))
  have he := Real.tendsto_log_atTop.eventually ((Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/8))) (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hl,hs,he] with n hn hL hs he Delta hDelta hDelta1
  intro eta K b k g
  let L := Real.log n
  have hn0 : 0 < n := by linarith
  have L0 : 0 < L := by linarith
  have dp : 0 < Delta := (Real.rpow_pos_of_pos L0 _).trans_le hDelta
  have ep : 0 < eta := by dsimp [eta]; positivity
  have kp : 0 < K := by dsimp [K]; positivity
  let v := 2/Delta
  have v0 : 0 < v := by dsimp [v]; positivity
  have v2 : 2 ≤ v := (le_div_iff₀ dp).mpr (by linarith)
  have bEq : b = 5*Real.log 2+3*Real.log v := by
    have H : K/eta = (2:ℝ)^5*v^3 := by
      dsimp [K,eta,v]; field_simp [dp.ne']; norm_num; ring
    dsimp only [b]
    rw [H,Real.log_mul (by positivity) (pow_pos v0 _).ne',Real.log_pow,Real.log_pow]
    norm_num
  have b0 : 0 ≤ b := by
    rw [bEq]
    have := Real.log_nonneg (by linarith : 1 ≤ v)
    positivity
  have h8 : 1 ≤ L^(1/8:ℝ) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (0:ℝ)≤1/8)
  have dl : L^(-1/8:ℝ) ≤ Delta :=
    (Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-1/8:ℝ)≤ -2/17)).trans hDelta
  have bi : Delta⁻¹ ≤ L^(1/8:ℝ) := by
    have H := (inv_le_inv₀ dp (Real.rpow_pos_of_pos L0 (-1/8:ℝ))).mpr dl
    rwa [show (-1/8:ℝ)= -(1/8) by norm_num,Real.rpow_neg L0.le,inv_inv] at H
  have bb : b ≤ 26*L^(1/8:ℝ) := by
    have H := Real.log_le_log (inv_pos.mpr dp) bi
    rw [Real.log_rpow L0] at H
    have logL : Real.log L ≤ L^(1/8:ℝ) := by
      change ‖Real.log L‖ ≤ (1:ℝ)*‖L^(1/8:ℝ)‖ at he
      have hL' : 1 ≤ L := hL
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL'),
        abs_of_nonneg (Real.rpow_nonneg L0.le _),one_mul] using he
    rw [bEq,show v=2*Delta⁻¹ by dsimp [v]; ring,
      Real.log_mul (by norm_num : (2:ℝ)≠0) (inv_pos.mpr dp).ne']
    linarith only [H,logL,h8,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have gp : 0 < g := by dsimp [g]; positivity
  have gupper : g ≤ 1/10 := by
    change eta/(400*(1+b)) ≤ 1/10
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [eta]; linarith only [b0,hDelta1]
  have glower : 1/(21600*L^(1/4:ℝ)) ≤ g := by
    have H : 1+b ≤ 27*L^(1/8:ℝ) := by linarith only [bb,h8]
    change 1/(21600*L^(1/4:ℝ)) ≤ (Delta/2)/(400*(1+b))
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hi := mul_le_mul_of_nonneg_right dl (show 0 ≤ 10800*L^(1/4:ℝ) by positivity)
    have hsum : L^(-1/8:ℝ)*L^(1/4:ℝ)=L^(1/8:ℝ) := by
      rw [← Real.rpow_add L0,show (-1/8:ℝ)+1/4=1/8 by norm_num]
    nlinarith only [H,hi,hsum]
  have gL : max 1 (Real.log (11/3)) ≤ g*L := by
    calc
      _ ≤ L^(1/2:ℝ)/21600 := by change 21600*max 1 (Real.log (11/3)) ≤ L^(1/2:ℝ) at hs; linarith
      _ ≤ L^(3/4:ℝ)/21600 := div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by norm_num)
      _ = (1/(21600*L^(1/4:ℝ)))*L := by
        have hprod : L^(3/4:ℝ)*L^(1/4:ℝ)=L := by rw [← Real.rpow_add L0,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
        field_simp [Real.rpow_pos_of_pos L0 (1/4:ℝ) |>.ne']; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right glower L0.le
  have LL : 200*(1+b) ≤ L := by
    have h1 : 1 ≤ g*L := (le_max_left _ _).trans gL
    change 1 ≤ eta/(400*(1+b))*L at h1
    rw [div_mul_eq_mul_div] at h1
    have h2 := (le_div_iff₀ (show 0 < 400*(1+b) by positivity)).mp h1
    have h3 := mul_le_mul_of_nonneg_right (show eta ≤ 1 by dsimp [eta]; linarith) L0.le
    linarith
  have hk : L/(200*(1+b)) ≤ (k:ℝ) := by
    have q : 2 ≤ L/(100*(1+b)) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h := Nat.lt_floor_add_one (L/(100*(1+b)))
    change L/(200*(1+b)) ≤ (⌊L/(100*(1+b))⌋₊:ℝ)
    rw [show (200*(1+b):ℝ) = (100*(1+b))*2 by ring, ← div_div]
    linarith only [q,h]
  refine ⟨gp,hk,?_⟩
  have hk' : (2*g)*L ≤ eta*(k:ℝ) := by
    have H := mul_le_mul_of_nonneg_left hk ep.le
    have H' : (2*g)*L = eta*(L/(200*(1+b))) := by
      dsimp [g]; field_simp [show 1+b ≠ 0 by positivity]; ring
    rwa [H'] 
  rw [placement_numeric_rpow n hn0, placement_numeric_rpow n hn0]
  have hfirst : Real.exp ((-1/5:ℝ)*L) ≤ Real.exp ((-2*g)*L) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) L0.le)
  calc
    _ ≤ Real.exp ((-2*g)*L)+(8/3:ℝ)*Real.exp ((-2*g)*L) :=
      add_le_add hfirst (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hk'])) (by norm_num))
    _ = (11/3:ℝ)*Real.exp ((-2*g)*L) := by ring
    _ ≤ Real.exp (g*L)*Real.exp ((-2*g)*L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [← Real.exp_log (by norm_num : (0:ℝ)<11/3)]
      exact Real.exp_le_exp.mpr ((le_max_right _ _).trans gL)
    _ = _ := by rw [←Real.exp_add]; congr 1; ring

end PSCC
