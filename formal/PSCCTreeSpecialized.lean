import PSCCTreeBudget
import PSCCTreeBuild
import PSCCTreeAsymptotic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PSCC

def paperTreeLoss (a b : ℝ) : ℕ → ℝ
  | 0 => 0
  | j+1 => 2 * paperTreeLoss a b j + a + b*((j:ℝ)+1)

theorem paper_tree_numeric_levels (n N a : ℝ) (P D : ℕ)
    (hn : 1 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1) (hN : n^(99/100:ℝ) ≤ N)
    (small : (Real.log 4 + 2*Real.log 8 + 2*(2*(P:ℝ)*Real.log a⁻¹)) * (2:ℝ)^D ≤
      Real.log n/100) :
    let k := fun j : ℕ => P*(j+1)
    let h := paperTreeLoss (Real.log 4 + 2*Real.log 8) (2*(P:ℝ)*Real.log a⁻¹)
    let lower := fun j => N*Real.exp (-(h j))
    let prune := fun j => lower j*a^(k j)/8
    lower 0 = N ∧ (∀ j, 0 < lower j) ∧ (∀ j, 0 < prune j) ∧
      (∀ j, lower (j+1) = (prune j)^2/(4*N)) ∧
      (∀ j < D, n^(9/10:ℝ) ≤ prune j) := by
  intro k h lower prune
  let A := Real.log 4 + 2*Real.log 8
  let b := Real.log a⁻¹
  let B := 2*(P:ℝ)*b
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hN0 : 0 < N := (Real.rpow_pos_of_pos hn0 _).trans_le hN
  have hb : 0 ≤ b := by
    exact Real.log_nonneg ((one_le_inv₀ ha).mpr ha1)
  have hA : 0 ≤ A := by
    unfold A
    have H4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have H8 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    linarith
  have hB : 0 ≤ B := by positivity
  have hab : Real.exp (-b) = a := by
    rw [show -b = Real.log a by simp [b], Real.exp_log ha]
  have hval (j : ℕ) : prune j = N * Real.exp (-(h j + Real.log 8 + B*((j:ℝ)+1)/2)) := by
    unfold prune lower
    rw [← hab, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, mul_div_assoc]
    have h8 : (8:ℝ) = Real.exp (Real.log 8) :=
      (Real.exp_log (by norm_num : (0:ℝ)<8)).symm
    rw [h8, ← Real.exp_sub, Real.log_exp]
    congr 2
    dsimp [k,B]
    push_cast
    ring
  refine ⟨by simp [lower,h,paperTreeLoss], (fun j => mul_pos hN0 (Real.exp_pos _)),
    (fun j => div_pos (mul_pos (mul_pos hN0 (Real.exp_pos _)) (pow_pos ha _)) (by norm_num)),
    ?_,?_⟩
  · intro j
    rw [hval]
    unfold lower
    have he : -(h (j+1)) =
        ((2:ℕ):ℝ)*(-(h j+Real.log 8+B*((j:ℝ)+1)/2))-Real.log 4 := by
      change -(2*h j+A+B*((j:ℝ)+1)) = _
      dsimp [A]
      ring
    rw [he, Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<4)]
    field_simp [hN0.ne']
    ring
  · intro j hj
    have hp := dyadic_pruned_loss_budget h A B D j hj hA hB
      (by simp [h,paperTreeLoss]) (fun _ _ => le_rfl)
    have hjD : j+1 ≤ D := Nat.succ_le_of_lt hj
    have hpow : (2:ℝ)^(j+1) ≤ (2:ℝ)^D := pow_le_pow_right₀ (by norm_num) hjD
    have hcoef : 0 ≤ A+2*B := by linarith
    have hcap : (A+2*B)*(2:ℝ)^(j+1) ≤ Real.log n/100 :=
      (mul_le_mul_of_nonneg_left hpow hcoef).trans small
    have hpr : h j + Real.log 8 + B*((j:ℝ)+1)/2 ≤ Real.log n/100 := by
      have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
      dsimp [A] at hp
      linarith
    rw [hval, Real.rpow_def_of_pos hn0]
    calc
      _ ≤ Real.exp (Real.log n*(99/100:ℝ)) * Real.exp (-(Real.log n/100)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [Real.log_nonneg hn])
      _ ≤ _ := mul_le_mul
        (by rwa [← Real.rpow_def_of_pos hn0])
        (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_pos _).le hN0.le

theorem paper_tree_aperture_budget (n lam : ℝ) (P j : ℕ)
    (hn : 0 ≤ n) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (hP : (2+Real.log (4/lam^2))/lam ≤ (P : ℝ)) :
    4*n*Real.exp (-lam*(↑(P*(j+1)):ℝ))/lam^2 ≤
      n*Real.exp (-2*((j:ℝ)+1)) := by
  have hP' := (div_le_iff₀ hl).mp hP
  have hlog : 0 ≤ Real.log (4/lam^2) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (pow_pos hl _)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hl1 hl.le]
  have hmul := mul_le_mul_of_nonneg_right hP' (show 0 ≤ (j:ℝ)+1 by positivity)
  have hex : Real.log (4/lam^2) - lam*(↑(P*(j+1)):ℝ) ≤ -2*((j:ℝ)+1) := by
    push_cast
    nlinarith [mul_nonneg hlog (Nat.cast_nonneg j : 0 ≤ (j:ℝ))]
  calc
    _ = n*Real.exp (Real.log (4/lam^2) - lam*(↑(P*(j+1)):ℝ)) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by positivity)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) hn

theorem paper_tree_root_lower (n N a : ℝ) (P D : ℕ)
    (hn : 1 ≤ n) (ha : 0 < a) (ha1 : a ≤ 1) (hN : n^(99/100:ℝ) ≤ N)
    (small : (Real.log 4 + 2*Real.log 8 + 2*(2*(P:ℝ)*Real.log a⁻¹)) * (2:ℝ)^D ≤
      Real.log n/100) :
    n^(98/100:ℝ) ≤ N*Real.exp
      (-(paperTreeLoss (Real.log 4+2*Real.log 8) (2*(P:ℝ)*Real.log a⁻¹) D)) := by
  let A := Real.log 4+2*Real.log 8
  let B := 2*(P:ℝ)*Real.log a⁻¹
  let h := paperTreeLoss A B
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hN0 : 0 < N := (Real.rpow_pos_of_pos hn0 _).trans_le hN
  have hA : 0 ≤ A := by
    exact add_nonneg (Real.log_nonneg (by norm_num)) (mul_nonneg (by norm_num)
      (Real.log_nonneg (by norm_num)))
  have hB : 0 ≤ B := by
    exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_inv₀ ha).mpr ha1))
  have hl := (dyadic_loss_budget h A B D hA hB (by simp [h,paperTreeLoss])
    (fun _ _ => le_rfl)).trans small
  rw [Real.rpow_def_of_pos hn0]
  calc
    _ = Real.exp (Real.log n*(99/100:ℝ)) * Real.exp (-(Real.log n/100)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul (by rwa [← Real.rpow_def_of_pos hn0])
      (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le hN0.le

open Filter Finset
open scoped Topology Pointwise
attribute [local instance] Classical.propDecidable

theorem paper_tree_construct_fixed_eventually (K η : ℝ) (hK : 1 ≤ K)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    let a := η/K
    let lam0 := η/(16*K)*η/4
    let P := ⌈(2+Real.log (4/lam0^2))/lam0⌉₊
    let C₀ := Real.log 4 + 2*Real.log 8 + 2*(2*(P:ℝ)*Real.log a⁻¹)
    let c := 1/(100*(C₀+1))
    ∀ᶠ n : ℝ in atTop, ∀ (A C Q W S : Family) (D : ℕ),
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
  intro a lam0 P C₀ c
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have ha : 0 < a := div_pos hη hK0
  have ha1 : a ≤ 1 := (div_le_one hK0).mpr (hη1.trans hK)
  have hlam : 0 < lam0 := by dsimp [lam0]; positivity
  have hlam1 : lam0 ≤ 1 := by
    have hh : η/(16*K) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hmul := mul_le_mul hh hη1 hη.le (by norm_num : (0:ℝ)≤1)
    dsimp [lam0]
    linarith
  have hP : (2+Real.log (4/lam0^2))/lam0 ≤ (P : ℝ) := Nat.le_ceil _
  have hC : 0 ≤ C₀ := by
    have h4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have h8 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
    have hb := Real.log_nonneg ((one_le_inv₀ ha).mpr ha1)
    dsimp [C₀]
    positivity
  have hcDen : 0 < C₀+1 := by linarith
  have hc : c ≤ 1 := by
    change 1/(100*(C₀+1)) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith)
  filter_upwards [eventually_ge_atTop (1:ℝ), tree_forbidden_budget_eventually_n K c hK0.le hc]
    with n hn hfor A C Q W S D hD haS hcS hs hQ hW hQmax hdiff hpop hsum
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  let N : ℝ := Q.card
  have hN0 : 0 < N := (Real.rpow_pos_of_pos hn0 _).trans_le hQ
  have hW0 : 0 < (W.card:ℝ) := (Real.rpow_pos_of_pos hn0 _).trans_le hW
  have hsmall : C₀*(2:ℝ)^D ≤ Real.log n/100 := by
    calc
      _ ≤ C₀*(c*Real.log n) := mul_le_mul_of_nonneg_left hD hC
      _ = (C₀/(C₀+1))*(Real.log n/100) := by dsimp only [c]; field_simp [hcDen.ne']; ring_nf; all_goals tauto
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

theorem paper_tree_dyadic_depth (r : ℝ) (hr : 1 ≤ r) :
    ∃ D : ℕ, r/2 < (2:ℝ)^D ∧ (2:ℝ)^D ≤ r := by
  let D := ⌊Real.log r/Real.log 2⌋₊
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (D : ℝ)*Real.log 2 ≤ Real.log r :=
    (le_div_iff₀ hl2).mp (Nat.floor_le (div_nonneg (Real.log_nonneg hr) hl2.le))
  have hhi : Real.log r < ((D:ℝ)+1)*Real.log 2 :=
    (div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one (Real.log r/Real.log 2))
  refine ⟨D,?_,?_⟩
  · have H : r < (2:ℝ)^(D+1) := by
      apply (Real.log_lt_log_iff hr0 (by positivity)).mp
      rw [Real.log_pow,Nat.cast_succ]
      exact hhi
    rw [pow_succ] at H
    exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr H
  · apply (Real.log_le_log_iff (by positivity) hr0).mp
    rwa [Real.log_pow]

end PSCC

