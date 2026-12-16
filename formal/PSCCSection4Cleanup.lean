import PSCCBSGWalks
import PSCCPairRepair

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- §4's two exceptional repairs, with the original pre-deletion family
    retained for all later common-pair growth tests. -/
theorem section4_cleanup (a : ℕ) (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A S R : Family) (P : Finset Family), A.card = n →
      R ⊆ A → (P.card:ℝ) ≤ (Real.log n)^a →
      differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 →
      (∀ s ∈ S, δ*(n:ℝ) ≤ ((partners A s).card:ℝ)) →
      ∃ (B F W : Family), B ⊆ A ∧ W ⊆ F ∧ F ⊆ S ∧
        (B.card:ℝ) ≤ C*Real.sqrt n ∧
        (∀ s ∈ S\W, CoversSum B s) ∧
        (∀ s ∈ F, ((residualPartners A R s).card:ℝ) ≤ δ*n/8) ∧
        ∀ s ∈ W, ∀ X ∈ activePieces A P s (δ/8), ∀ Y ∈ activePieces A P s (δ/8),
          let SX := F.filter fun t => X ∈ activePieces A P t (δ/8)
          let SY := F.filter fun t => Y ∈ activePieces A P t (δ/8)
          (n:ℝ)/(Real.log n)^(4*a+12) < (((SX∩SY)-(SX∩SY)).card:ℝ) := by
  classical
  let ξ := δ/8
  have ξ0 : 0 < ξ := by unfold ξ; positivity
  have ξ1 : ξ ≤ 1 := by unfold ξ; linarith
  obtain ⟨C₀,c₀,ev₀⟩ := sparse_repair_cover_asymptotic 6 ξ ξ0 ξ1
  obtain ⟨C₁,c₁,ev₁⟩ := sparse_repair_cover_asymptotic (4*a+12) δ δ0 δ1
  refine ⟨C₀+C₁,by positivity,?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Llarge := hlim.eventually_ge_atTop (max 1 (4/ξ^4))
  filter_upwards [ev₀,ev₁,Llarge,eventually_ge_atTop (1:ℕ)] with n ev₀ ev₁ Llarge n1
    A S R P hn hR pieces energy popular
  let L : ℝ := Real.log n
  let x : ℝ := n
  have x0 : 0 < x := Nat.cast_pos.mpr (by omega)
  have L1 : 1 ≤ L := (le_max_left _ _).trans Llarge
  have L0 : 0 < L := by linarith
  have kL : 4/ξ^4 ≤ L := (le_max_right _ _).trans Llarge
  have expSqrt : Real.exp (L/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos x0]
    congr 1
    change L/2 = L*(1/2)
    ring
  let S₀ := S.filter fun s => ξ*x ≤ (residualPartners A R s).card
  let F := S\S₀
  let θ := ξ^2*x/2
  obtain ⟨E,_,eSize,contain⟩ := residual_popular_difference_pool A R θ (x^3/L^8) (by positivity) energy
  have es : (E.card:ℝ) ≤ x/L^6 := by
    have H : x^3/L^8/θ^2 = (4/ξ^4)*x/L^8 := by
      unfold θ
      field_simp [x0.ne',ξ0.ne',L0.ne']
      ring
    rw [H] at eSize
    refine eSize.trans ?_
    have hK : 4/ξ^4 ≤ L^2 := kL.trans (by nlinarith only [mul_nonneg (by linarith : 0 ≤ L) (sub_nonneg.mpr L1)])
    calc
      _ ≤ L^2*x/L^8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK x0.le) (by positivity)
      _ = _ := by field_simp [L0.ne']; ring
  obtain ⟨B₀,b₀,s₀,f₀⟩ := ev₀ A S₀ E (residualPartners A R) hn
    (fun s _ a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,hR (mem_filter.mp ha).2⟩)
    (fun s hs => by rw [hn]; exact (mem_filter.mp hs).2)
    (fun s _ t _ H => contain s t (by rwa [hn] at H)) es
  have size₀ : (B₀.card:ℝ) ≤ C₀*Real.sqrt n := by
    change (B₀.card:ℝ) ≤ C₀*(Real.exp (L/2)/L^((6:ℝ)/2)*L^3) at s₀
    rw [expSqrt,show (6:ℝ)/2=(3:ℕ) by norm_num,Real.rpow_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ L0.ne')] at s₀
    exact s₀
  let H := x/L^(4*a+12)
  let cost := C₁*(Real.exp (L/2)/L^(((4*a+12:ℕ):ℝ)/2)*L^3)
  obtain ⟨B₁,b₁,W,ws,s₁,f₁,large⟩ :=
    remove_small_active_pairs A F P ξ H cost (by unfold cost; positivity) (by
      intro X _ Y _ SX SY G hG
      apply ev₁ A G (G-G) (partners A) hn (fun _ _ => Subset.rfl)
      · intro s hs
        rw [hn]
        exact popular s ((mem_sdiff.mp ((mem_filter.mp (mem_inter.mp hs).1).1)).1)
      · intro s hs t ht _
        exact sub_mem_sub hs ht
      · exact hG)
  have size₁ : (B₁.card:ℝ) ≤ C₁*Real.sqrt n := by
    have pow_le : (P.card:ℝ)^2 ≤ L^(2*a) := by
      rw [mul_comm 2 a,pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) pieces 2
    have e : (((4*a+12:ℕ):ℝ)/2) = ((2*a+6:ℕ):ℝ) := by push_cast; ring
    have pos : 0 ≤ C₁*Real.sqrt n := by positivity
    have cf : L^(2*a)*cost = C₁*Real.sqrt n / L^3 := by
      unfold cost
      rw [expSqrt,e,Real.rpow_natCast,pow_add]
      field_simp [L0.ne']
      ring
    refine s₁.trans ((mul_le_mul_of_nonneg_right pow_le (by unfold cost; positivity)).trans ?_)
    rw [cf]
    exact div_le_self pos (one_le_pow₀ L1)
  refine ⟨B₀∪B₁,F,W,union_subset b₀ b₁,ws,sdiff_subset,?_,?_,?_,large⟩
  · have c : ((B₀∪B₁).card:ℝ) ≤ (B₀.card:ℝ)+B₁.card := by exact_mod_cast card_union_le B₀ B₁
    linarith only [c,size₀,size₁]
  · intro s hs
    by_cases h : s ∈ S₀
    · exact coversSum_of_subset subset_union_left (f₀ s h)
    · exact coversSum_of_subset subset_union_right (f₁ s (mem_sdiff.mpr ⟨
        mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,h⟩,(mem_sdiff.mp hs).2⟩))
  · intro s hs
    have h : ¬ξ*x ≤ ((residualPartners A R s).card:ℝ) := fun h =>
      (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨(mem_sdiff.mp hs).1,h⟩)
    exact (lt_of_not_ge h).le.trans_eq (by unfold ξ x; ring)

end PSCC
