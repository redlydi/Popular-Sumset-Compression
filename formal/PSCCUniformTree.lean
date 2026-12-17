import PSCCTreeSpecialized
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
namespace PSCC
open Filter Asymptotics
open scoped Topology

noncomputable def paperUniformEta (Delta : ℝ) : ℝ := Delta/2
noncomputable def paperUniformK (Delta : ℝ) : ℝ := 128/Delta^2
noncomputable def paperUniformTreeA (Delta : ℝ) : ℝ := paperUniformEta Delta/paperUniformK Delta
noncomputable def paperUniformTreeLambda (Delta : ℝ) : ℝ :=
  paperUniformEta Delta/(16*paperUniformK Delta)*paperUniformEta Delta/4
noncomputable def paperUniformTreeP (Delta : ℝ) : ℕ :=
  let lam := paperUniformTreeLambda Delta
  ⌈(2+Real.log (4/lam^2))/lam⌉₊
noncomputable def paperUniformTreeC (Delta : ℝ) : ℝ :=
  Real.log 4 + 2*Real.log 8 + 2*(2*(paperUniformTreeP Delta:ℝ)*Real.log (paperUniformTreeA Delta)⁻¹)
noncomputable def paperUniformTreec (Delta : ℝ) : ℝ := 1/(100*(paperUniformTreeC Delta+1))

theorem uniform_tree_constant_bounds (Delta : ℝ) (hd : 0 < Delta) (hd1 : Delta ≤ 1) :
    let z := Real.log (2/Delta)
    (paperUniformTreeP Delta:ℝ) ≤ 2000000*Delta⁻¹^4*z ∧
    0 ≤ paperUniformTreeC Delta ∧
    paperUniformTreeC Delta+1 ≤ 110000000*Delta⁻¹^4*z^2 := by
  intro z
  let v := 2/Delta
  have v0 : 0 < v := by dsimp [v]; positivity
  have v2 : 2 ≤ v := (le_div_iff₀ hd).mpr (by linarith)
  have l2lo : (1/2:ℝ) ≤ Real.log 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
    rw [Real.log_inv] at hh
    norm_num at hh ⊢
    linarith
  have l2hi : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have zlo : (1/2:ℝ) ≤ z := l2lo.trans (Real.log_le_log (by norm_num) v2)
  have z0 : 0 ≤ z := by linarith
  have hi : 1 ≤ Delta⁻¹ := (one_le_inv₀ hd).mpr hd1
  have hi4 : 1 ≤ Delta⁻¹^4 := one_le_pow₀ hi
  let lam := paperUniformTreeLambda Delta
  have lamInv : lam⁻¹ = 32768*Delta⁻¹^4 := by
    dsimp [lam,paperUniformTreeLambda,paperUniformEta,paperUniformK]
    field_simp [hd.ne']; ring
  have lam0 : 0 < lam := by
    dsimp [lam,paperUniformTreeLambda,paperUniformEta,paperUniformK]
    positivity
  have laml : Real.log (4/lam^2) = 24*Real.log 2+8*z := by
    rw [div_eq_mul_inv,← inv_pow,lamInv]
    have eq : 4*(32768*Delta⁻¹^4)^2 = (2:ℝ)^24*v^8 := by
      dsimp [v]; field_simp [hd.ne']; norm_num; ring
    rw [eq,Real.log_mul (by positivity) (pow_pos v0 _).ne',Real.log_pow,Real.log_pow]
    norm_num; rfl
  have al : Real.log (paperUniformTreeA Delta)⁻¹ = 5*Real.log 2+3*z := by
    have eq : (paperUniformTreeA Delta)⁻¹ = (2:ℝ)^5*v^3 := by
      dsimp [paperUniformTreeA,paperUniformEta,paperUniformK,v]
      field_simp [hd.ne']; norm_num; ring
    rw [eq,Real.log_mul (by positivity) (pow_pos v0 _).ne',Real.log_pow,Real.log_pow]
    norm_num; rfl
  have p : (paperUniformTreeP Delta:ℝ) ≤ 2000000*Delta⁻¹^4*z := by
    have hlog : 0 ≤ Real.log (4/lam^2) := by rw [laml]; positivity
    have hh := Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ 2+Real.log (4/lam^2)) lam0.le)
    change (paperUniformTreeP Delta:ℝ) < _ at hh
    rw [div_eq_mul_inv,lamInv,laml] at hh
    have htmp : 2+24*Real.log 2+8*z ≤ 60*z := by linarith
    have H := mul_le_mul_of_nonneg_right htmp (show 0 ≤ 32768*Delta⁻¹^4 by positivity)
    have H' := mul_le_mul_of_nonneg_right hi4 z0
    nlinarith only [H,H',zlo,hh]
  have al0 : 0 ≤ Real.log (paperUniformTreeA Delta)⁻¹ := by rw [al]; positivity
  have al13 : Real.log (paperUniformTreeA Delta)⁻¹ ≤ 13*z := by rw [al]; linarith
  have lg4 : Real.log 4 = 2*Real.log 2 := by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.log_pow]; norm_num
  have lg8 : Real.log 8 = 3*Real.log 2 := by rw [show (8:ℝ)=(2:ℝ)^3 by norm_num,Real.log_pow]; norm_num
  refine ⟨p, by dsimp [paperUniformTreeC]; positivity,?_⟩
  have H := mul_le_mul p al13 al0 (by positivity : 0 ≤ 2000000*Delta⁻¹^4*z)
  have HH := mul_le_mul_of_nonneg_right hi4 (sq_nonneg z)
  have hz : (1/4:ℝ) ≤ z^2 := by nlinarith only [zlo,sq_nonneg (z-1/2)]
  dsimp only [paperUniformTreeC]
  rw [lg4,lg8]
  nlinarith only [H,HH,hz,l2hi]


theorem uniform_tree_parameter_growth :
    ∀ᶠ L : ℝ in atTop, ∀ Delta : ℝ, L^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      0 < paperUniformTreec Delta ∧ paperUniformTreec Delta ≤ 1 ∧
      L^(1/4:ℝ)/44000000000 ≤ paperUniformTreec Delta*L ∧
      4*paperUniformK Delta ≤ Real.exp (L/2) := by
  have hh := (isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8))) (by norm_num : (0:ℝ)<1)
  have he := (tendsto_exp_mul_div_rpow_atTop (1/4:ℝ) (1/2:ℝ) (by norm_num)).eventually_ge_atTop 512
  filter_upwards [eventually_ge_atTop (1:ℝ),hh,he] with L hL hh he Delta hl hd1
  have L0 : 0 < L := by linarith
  have hd : 0 < Delta := (Real.rpow_pos_of_pos L0 _).trans_le hl
  obtain ⟨_,C0,CB⟩ := uniform_tree_constant_bounds Delta hd hd1
  let z := Real.log (2/Delta)
  let c := paperUniformTreec Delta
  have c0 : 0 < c := by dsimp [c,paperUniformTreec]; positivity
  have c1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hi : Delta⁻¹ ≤ L^(2/17:ℝ) := by
    have H := (inv_le_inv₀ hd (Real.rpow_pos_of_pos L0 (-2/17:ℝ))).mpr hl
    rwa [show (-2/17:ℝ)= -(2/17) by norm_num,Real.rpow_neg L0.le,inv_inv] at H
  have z0 : 0 ≤ z := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have zB : z ≤ 2*L^(1/8:ℝ) := by
    have hi0 : 0 < Delta⁻¹ := inv_pos.mpr hd
    have lg := Real.log_le_log hi0 hi
    rw [Real.log_rpow L0] at lg
    have logs : Real.log L ≤ L^(1/8:ℝ) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hL),
        abs_of_nonneg (Real.rpow_nonneg L0.le _),one_mul] using hh
    have hpower : 1 ≤ L^(1/8:ℝ) := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (0:ℝ)≤1/8)
    dsimp [z]
    rw [div_eq_mul_inv, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hi0.ne']
    linarith only [lg,logs,hpower,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have p4 : Delta⁻¹^4 ≤ L^(1/2:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hi 4).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul L0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
  have p2 : Delta⁻¹^2 ≤ L^(1/4:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hi 2).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul L0.le]
    apply Real.rpow_le_rpow_of_exponent_le hL
    norm_num
  have hcp : paperUniformTreeC Delta+1 ≤ 440000000*L^(3/4:ℝ) := by
    calc
      _ ≤ 110000000*Delta⁻¹^4*z^2 := CB
      _ ≤ 110000000*L^(1/2:ℝ)*(2*L^(1/8:ℝ))^2 := by gcongr
      _ = _ := by
        have e : (L^(1/8:ℝ))^2 = L^(1/4:ℝ) := by
          rw [←Real.rpow_natCast,← Real.rpow_mul L0.le]; norm_num
        rw [mul_pow,e,show (3/4:ℝ)=1/2+1/4 by norm_num,Real.rpow_add L0]
        ring
  refine ⟨c0,c1,?_,?_⟩
  · have cB : 1/(44000000000*L^(3/4:ℝ)) ≤ c := by
      apply div_le_div_of_nonneg_left (by norm_num) (by dsimp [paperUniformTreeC] at C0; positivity)
      linarith only [hcp]
    calc
      _ = (1/(44000000000*L^(3/4:ℝ)))*L := by
        have h : L^(1/4:ℝ)*L^(3/4:ℝ) = L := by
          rw [← Real.rpow_add L0,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
        field_simp [Real.rpow_pos_of_pos L0 (3/4:ℝ) |>.ne']; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right cB L0.le
  · have hh' : 512*L^(1/4:ℝ) ≤ Real.exp (L/2) := by
      have hh'' : 512 ≤ Real.exp (L/2)/L^(1/4:ℝ) := by rwa [show L/2 = (1/2:ℝ)*L by ring]
      exact (le_div_iff₀ (by positivity)).mp hh''
    calc
      _ = 512*Delta⁻¹^2 := by dsimp [paperUniformK]; rw [inv_pow]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left p2 (by norm_num)).trans hh'

theorem uniform_tree_depth_and_forbidden_eventually :
    ∀ᶠ n : ℝ in atTop, ∀ Delta : ℝ, (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      let c := paperUniformTreec Delta
      let K := paperUniformK Delta
      (∃ D : ℕ, 0 < D ∧ c*Real.log n/2 < (2:ℝ)^D ∧ (2:ℝ)^D ≤ c*Real.log n) ∧
      ∀ (D j : ℕ) (Q U W : ℝ), j < D → (2:ℝ)^D ≤ c*Real.log n →
        0 ≤ Q → Q ≤ K*n → n^(9/10:ℝ) ≤ U → n^(99/100:ℝ) ≤ W →
        (2*(⌈Real.exp ((Real.log n)^(3/4:ℝ))⌉₊:ℝ)+1)^(j+1)*4*Q ≤ U*W := by
  have ht := Real.tendsto_log_atTop.eventually uniform_tree_parameter_growth
  have ho := Real.tendsto_log_atTop.eventually tree_offset_count_eventually
  have hr := Real.tendsto_log_atTop.eventually (((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4))).eventually_ge_atTop 88000000000)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht,ho,hr] with n hn ht ho hr Delta hl hd1
  intro c K
  let L := Real.log n
  have L0 : 0 ≤ L := Real.log_nonneg hn
  have hn0 : 0 < n := by linarith
  obtain ⟨c0,c1,cL,hh⟩ := ht Delta hl hd1
  have hb : 2 ≤ c*L := by linarith only [cL,hr]
  obtain ⟨D,hDl,hDu⟩ := paper_tree_dyadic_depth (c*L) (by linarith)
  have hD0 : 0 < D := by
    by_contra! h
    have hz : D = 0 := by omega
    rw [hz,pow_zero] at hDl
    linarith
  refine ⟨⟨D,hD0,hDl,hDu⟩,?_⟩
  intro d j Q U W hj hd hQ hQn hU hW
  have hdl : (2:ℝ)^d ≤ L := hd.trans ((mul_le_mul_of_nonneg_right c1 L0).trans_eq (one_mul _))
  apply tree_forbidden_product_numeric L K _ Q U W L0 (by dsimp [K,paperUniformK]; positivity)
    (by positivity) hQ hh (ho d j hj hdl)
  · rwa [Real.exp_log hn0]
  · rw [mul_comm,← Real.rpow_def_of_pos hn0]; exact hU
  · rw [mul_comm,← Real.rpow_def_of_pos hn0]; exact hW

open Finset
open scoped Pointwise
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000 in
theorem paper_tree_construct_uniform_eventually :
    ∀ᶠ n : ℝ in atTop, ∀ Delta : ℝ, (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
    let K := paperUniformK Delta
    let η := paperUniformEta Delta
    let P := paperUniformTreeP Delta
    let c := paperUniformTreec Delta
    ∀ (A C Q W S : Family) (D : ℕ),
      (2:ℝ)^D ≤ c*Real.log n →
      (A.card:ℝ) ≤ n → (C.card:ℝ) ≤ n → S.Nonempty →
      n^(99/100:ℝ) ≤ (Q.card:ℝ) → n^(99/100:ℝ) ≤ (W.card:ℝ) →
      (Q.card:ℝ) ≤ K*n → ((diff C Q).card:ℝ) ≤ K*n →
      (∀ s ∈ S, η*n ≤ reps C A s) → ((Q+W).card:ℝ) ≤ 2*Q.card →
      ∃ (X X' T : ℕ → Family) (u : ℕ → ℤ),
        X 0 = Q ∧ (∀ j ≤ D, X j ⊆ Q) ∧ n^(98/100:ℝ) ≤ (X D).card ∧
        (∀ j < D, X' j ⊆ X j ∧ (T j).card ≤ P*(j+1) ∧
          X' j + T j ⊆ C ∧ X (j+1) = merged (X' j) (u j) ∧
          (((diff S (X' j)).filter (fails A (T j))).card:ℝ) ≤
            n*Real.exp (-2*((j:ℝ)+1))) ∧
        shortIndependent (⌈Real.exp ((Real.log n)^(3/4:ℝ))⌉₊ : ℤ)
          (fun i : Fin D => u i.val) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),uniform_tree_depth_and_forbidden_eventually,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with n hn huni hL Delta hDelta hDelta1
  intro K η P c A C Q W S D hD haS hcS hs hQ hW hQmax hdiff hpop hsum
  obtain ⟨_,hfor⟩ := huni Delta hDelta hDelta1
  have hnDelta : 0 < Delta := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le hDelta
  have hK : 1 ≤ K := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hη : 0 < η := by dsimp [η,paperUniformEta]; positivity
  have hη1 : η ≤ 1 := by dsimp [η,paperUniformEta]; linarith
  let a := η/K
  let lam0 := paperUniformTreeLambda Delta
  let C₀ := paperUniformTreeC Delta
  have ha : 0 < a := div_pos hη hK0
  have ha1 : a ≤ 1 := (div_le_one hK0).mpr (hη1.trans hK)
  have hlam : 0 < lam0 := by
    change 0 < η/(16*K)*η/4
    positivity
  have hlam1 : lam0 ≤ 1 := by
    change η/(16*K)*η/4 ≤ 1
    have hh : η/(16*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmul := mul_le_mul hh hη1 hη.le (by norm_num : (0:ℝ)≤1)
    linarith
  have hP : (2+Real.log (4/lam0^2))/lam0 ≤ (P : ℝ) := Nat.le_ceil _
  have hC : 0 ≤ C₀ := (uniform_tree_constant_bounds Delta hnDelta hDelta1).2.1
  have hcDen : 0 < C₀+1 := by linarith
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  let N : ℝ := Q.card
  have hN0 : 0 < N := (Real.rpow_pos_of_pos hn0 _).trans_le hQ
  have hW0 : 0 < (W.card:ℝ) := (Real.rpow_pos_of_pos hn0 _).trans_le hW
  have hsmall : C₀*(2:ℝ)^D ≤ Real.log n/100 := by
    calc
      _ ≤ C₀*(c*Real.log n) := mul_le_mul_of_nonneg_left hD hC
      _ = (C₀/(C₀+1))*(Real.log n/100) := by dsimp only [c,paperUniformTreec]; field_simp [hcDen.ne']; ring_nf; all_goals tauto
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity : 0<C₀+1)).mpr (by linarith : C₀ ≤ C₀+1))
          (div_nonneg (Real.log_nonneg hn) (by norm_num))
  let k := fun j : ℕ => P*(j+1)
  let h := paperTreeLoss (Real.log 4+2*Real.log 8) (2*(P:ℝ)*Real.log a⁻¹)
  let lower := fun j => N*Real.exp (-(h j))
  let prune := fun j => lower j*a^(k j)/8
  obtain ⟨hl0,hlpos,hppos,hstep,hplarge⟩ :=
    paper_tree_numeric_levels n N a P D hn ha ha1 hQ hsmall
  let R : ℤ := (⌈Real.exp ((Real.log n)^(3/4:ℝ))⌉₊ : ℕ)
  have hR : 0 ≤ R := Int.natCast_nonneg _
  have hRval : ((2*R.toNat+1:ℕ):ℝ) = 2*(⌈Real.exp ((Real.log n)^(3/4:ℝ))⌉₊ : ℝ)+1 := by simp [R]
  have forbid : ∀ j < D, ∀ U : Family, prune j ≤ (U.card:ℝ) →
      (W.card:ℝ)*((2*R.toNat+1:ℕ):ℝ)^(j+1)*(U.card:ℝ) ≤
        ((U.card:ℝ)^2*(W.card:ℝ)^2/(2*Q.card))/2 := by
    intro j hj U hU
    have hf := hfor D j Q.card U.card W.card hj hD (Nat.cast_nonneg _) hQmax
      ((hplarge j hj).trans hU) hW
    have hp : 0 < 4*N := by positivity
    rw [hRval]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    apply (le_div_iff₀ (show 0 < 2*(Q.card:ℝ) by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_right hf
      (mul_nonneg (Nat.cast_nonneg U.card) (Nat.cast_nonneg W.card))
    nlinarith only [hm]
  obtain ⟨X,X',T,u,hX0,hXL,hX',hind⟩ := paper_tree_construct A C Q W S n K η D
    k lower prune R hn0 hK hη hR haS hcS
    (card_pos.mp (Nat.cast_pos.mp hN0)) (card_pos.mp (Nat.cast_pos.mp hW0)) hs hdiff hpop hsum
    hl0.le (fun j _ => hlpos j) (fun j _ => hppos j) (fun _ _ => le_rfl)
    (fun j _ => (hstep j).le) forbid
  refine ⟨X,X',T,u,hX0,(fun j hj => (hXL j hj).1),?_,?_,hind⟩
  · exact (paper_tree_root_lower n N a P D hn ha ha1 hQ hsmall).trans (hXL D le_rfl).2
  · intro j hj
    obtain ⟨h₁,h₂,h₃,h₄,_,h₅⟩ := hX' j hj
    exact ⟨h₁,h₂,h₃,h₄,h₅.trans (paper_tree_aperture_budget n lam0 P j hn0.le hlam hlam1 hP)⟩
end PSCC
