import PSCCBSGWalks
import PSCCPieceGrowth
import PSCCActiveGrouping

namespace PSCC
set_option maxRecDepth 4000
open Finset
open scoped BigOperators Pointwise

theorem section4_bsg_parameter_budget (L n : ℝ) (hL : 2 ≤ L) (hn : 0 ≤ n) :
    let α := 1/(2*L^8)
    let k := ⌈120000/α^10⌉₊
    0 < α ∧ 8/(3*α) ≤ L^200 ∧ n/L^200 ≤ 3*α*n/8 ∧
      120000/α^10 ≤ (k : ℝ) ∧ (k : ℝ) ≤ L^200 := by
  intro α k
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hα : 0 < α := by dsimp [α]; positivity
  have h192 : (16:ℝ)/3 ≤ L^192 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 192
    norm_num at hh ⊢
    linarith
  have h8 : 0 < L^8 := pow_pos hL0 _
  have hcount : 8/(3*α) ≤ L^200 := by
    calc
      _ = ((16:ℝ)/3)*L^8 := by dsimp [α]; field_simp [hL0.ne'] ; ring
      _ ≤ L^192*L^8 := mul_le_mul_of_nonneg_right h192 h8.le
      _ = _ := by rw [← pow_add]
  have hsize : n/L^200 ≤ 3*α*n/8 := by
    have hc : (16:ℝ)/3 ≤ L^192 := h192
    apply (div_le_iff₀ (pow_pos hL0 _)).mpr
    have he : (3*α*n/8)*L^200 = (3/16:ℝ)*L^192*n := by
      dsimp [α]
      field_simp [hL0.ne'] ; ring
    rw [he]
    have hh : (1:ℝ) ≤ (3/16:ℝ)*L^192 := by linarith
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh hn
  have hc : 120000/α^10 = (122880000:ℝ)*L^80 := by
    dsimp [α]
    field_simp [hL0.ne'] ; ring
  have h120 : (122880001:ℝ) ≤ L^120 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 120
    norm_num at hh ⊢
    linarith
  have h80 : 1 ≤ L^80 := one_le_pow₀ hL1
  refine ⟨hα,hcount,hsize,Nat.le_ceil _,?_⟩
  have hk : (k : ℝ) < 120000/α^10+1 := Nat.ceil_lt_add_one (by positivity)
  calc
    _ ≤ 120000/α^10+1 := hk.le
    _ ≤ (122880001:ℝ)*L^80 := by rw [hc]; linarith
    _ ≤ L^120*L^80 := mul_le_mul_of_nonneg_right h120 (pow_nonneg hL0.le _)
    _ = _ := by rw [← pow_add]

theorem section4_piece_parameters (A F : Family) (P : Finset Family) (hA : A.Nonempty)
    (L δ : ℝ) (hL : 2 ≤ L) (hδ : 0 < δ) (logLarge : 8/δ ≤ L^200)
    (hcount : (P.card : ℝ) ≤ 8/(3*(1/(2*L^8))))
    (hRA : ∀ X ∈ P, X ⊆ A)
    (pieces : ∀ X ∈ P, 3*(1/(2*L^8))*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
      ((diff X X).card : ℝ) ≤ 120000*(X.card : ℝ)/(1/(2*L^8))^10) :
    (P.card : ℝ) ≤ L^200 ∧
    ∃ (K : ℚ≥0) (Lpiece : Family → Family), (K : ℝ) ≤ L^200 ∧
      ∀ X ∈ P, X.Nonempty ∧ (A.card : ℝ)/L^200 ≤ X.card ∧
        ((X-X).card : ℚ≥0) ≤ K * X.card ∧
        (F.filter fun s => X ∈ activePieces A P s (δ/8)) ⊆ Lpiece X+(X-X) ∧
        ((Lpiece X).card : ℝ) ≤ L^400 := by
  classical
  let n : ℝ := A.card
  let α := 1/(2*L^8)
  let k := ⌈120000/α^10⌉₊
  let K : ℚ≥0 := k
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  have hL0 : 0 < L := by linarith
  obtain ⟨_,hCnt,hMin,hKlo,hKhi⟩ := section4_bsg_parameter_budget L n hL hn.le
  have hsize (X : Family) (hX : X ∈ P) : n/L^200 ≤ (X.card : ℝ) :=
    hMin.trans (pieces X hX).1
  have cover (X : Family) : ∃ T : Family,
      X ∈ P → (F.filter fun s => X ∈ activePieces A P s (δ/8)) ⊆ T+(X-X) ∧
        (T.card : ℝ) ≤ L^400 := by
    by_cases hXP : X ∈ P
    · let β := (δ/8)*(X.card : ℝ)
      let S := F.filter fun s => X ∈ activePieces A P s (δ/8)
      have hXm : 0 < (X.card : ℝ) := (div_pos hn (pow_pos hL0 _)).trans_le (hsize X hXP)
      have hβ : 0 < β := by dsimp [β]; positivity
      have hD (s : ℤ) (hs : s ∈ S) : β ≤ (A.filter (fun a => s-a ∈ X)).card := by
        change β ≤ (residualPartners A X s).card
        rw [residual_partner_first_card A X (hRA X hXP) s]
        exact (mem_filter.mp (mem_filter.mp hs).2).2
      obtain ⟨T,_,ht,hcov⟩ := piece_targets_translate_cover A X S β hβ hD
      refine ⟨T,fun _ => ⟨hcov,?_⟩⟩
      have hlower : (δ/8)*(n/L^200) ≤ β :=
        mul_le_mul_of_nonneg_left (hsize X hXP) (by positivity)
      calc
        _ ≤ n/β := (le_div_iff₀ hβ).mpr ht
        _ ≤ n/((δ/8)*(n/L^200)) := div_le_div_of_nonneg_left hn.le (by positivity) hlower
        _ = (8/δ)*L^200 := by field_simp [hL0.ne',hn.ne',hδ.ne']; ring
        _ ≤ L^200*L^200 := mul_le_mul_of_nonneg_right logLarge (by positivity)
        _ = _ := by rw [← pow_add]
    · exact ⟨∅,fun h => False.elim (hXP h)⟩
  let translates := fun X => Classical.choose (cover X)
  refine ⟨hcount.trans hCnt,K,translates,by simpa [K,k,α] using hKhi,?_⟩
  intro X hx
  have hg := Classical.choose_spec (cover X) hx
  refine ⟨card_pos.mp (by exact_mod_cast (div_pos hn (pow_pos hL0 _)).trans_le (hsize X hx)),
    hsize X hx,?_,hg.1,hg.2⟩
  have hdiff : diff X X = X-X := by
    ext d
    constructor
    · intro hd
      obtain ⟨a,ha,hd⟩ := mem_biUnion.mp hd
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
      exact mem_sub.mpr ⟨a,ha,b,hb,rfl⟩
    · intro hd
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hd
      exact mem_biUnion.mpr ⟨a,ha,mem_image.mpr ⟨b,hb,rfl⟩⟩
  have hC : ((X-X).card : ℝ) ≤ (k : ℝ)*X.card := by
    rw [← hdiff]
    calc
      _ ≤ 120000 * (X.card : ℝ)/α^10 := (pieces X hx).2
      _ = (120000/α^10)*(X.card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKlo (Nat.cast_nonneg _)
  dsimp [K]
  exact_mod_cast hC

theorem section4_uniform_translate_budget (L δ : ℝ) (hL : 2 ≤ L)
    (hδ : 0 < δ) (density : 1 ≤ δ^9 * L) :
    8/δ ≤ L^200 := by
  have hL0 : 0 < L := by linarith
  have hh : (8:ℝ)^9 ≤ L^1799 := by
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hL 1799
    norm_num at H ⊢
    linarith
  have hP : (8:ℝ)^9 ≤ (L^200*δ)^9 := by
    apply hh.trans
    calc
      _ ≤ L^1799*(δ^9*L) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left density (pow_nonneg hL0.le _)
      _ = _ := by ring
  exact (div_le_iff₀ hδ).mpr
    (le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity) hP)

theorem section4_piece_uniform_growth_constant (L n z b K : ℝ)
    (hL : 0 ≤ L) (hz0 : 0 ≤ z) (hb0 : 0 ≤ b) (hK0 : 0 ≤ K)
    (hz : z ≤ n) (hb : b ≤ L^400) (hK : K ≤ L^200) :
    b^2 * (K^5 * z) ≤ n*L^1800 := by
  calc
    _ ≤ (L^400)^2 * ((L^200)^5 * n) :=
      mul_le_mul (pow_le_pow_left₀ hb0 hb 2)
        (mul_le_mul (pow_le_pow_left₀ hK0 hK 5) hz hz0 (pow_nonneg (pow_nonneg hL 200) 5))
        (mul_nonneg (pow_nonneg hK0 5) hz0) (sq_nonneg _)
    _ = ((L^400)^2 * (L^200)^5) * n := by rw [mul_assoc]
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm]

end PSCC

