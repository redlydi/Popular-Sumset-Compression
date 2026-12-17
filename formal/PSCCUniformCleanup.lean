import PSCCSection4Cleanup
import PSCCUniformSparse

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- The large-density regime supplies both the moving sparse-repair cutoff
and the inverse fourth-power bound needed for the residual difference pool. -/
theorem section4_uniform_delta_lower (L δ : ℝ) (L0 : 0 < L) (δ0 : 0 < δ)
    (hδ : 1 < L*δ^9) :
    L^(-1/9:ℝ) ≤ δ ∧ (δ⁻¹)^4 ≤ L^(4/9:ℝ) := by
  have invL : L⁻¹ ≤ δ^9 := by
    simpa [one_div] using ((div_le_iff₀ L0).mpr
      (show (1:ℝ) ≤ δ^9*L by linarith only [hδ]))
  have h := Real.rpow_le_rpow (inv_nonneg.mpr L0.le) invL (by norm_num : (0:ℝ) ≤ 1/9)
  rw [← Real.rpow_neg_one L, ← Real.rpow_natCast, ← Real.rpow_mul L0.le,
    ← Real.rpow_mul δ0.le] at h
  norm_num at h
  refine ⟨by simpa only [show (-1/9:ℝ) = -(1/9) by norm_num] using h,?_⟩
  have z := (inv_le_inv₀ δ0 (Real.rpow_pos_of_pos L0 _)).mpr h
  rw [Real.rpow_neg L0.le,inv_inv] at z
  have zz := pow_le_pow_left₀ (inv_nonneg.mpr δ0.le) z 4
  have eq : L^(4/9:ℝ) = (L^(1/9:ℝ))^4 := by
    rw [show (4/9:ℝ) = (1/9)*4 by norm_num,Real.rpow_mul L0.le]
    exact Real.rpow_natCast _ 4
  rwa [eq]

theorem section4_uniform_cleanup (a : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 1 < Real.log n*δ^9 →
      ∀ (A S R : Family) (P : Finset Family), A.card = n →
      R ⊆ A → (P.card:ℝ) ≤ (Real.log n)^a →
      differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 →
      (∀ s ∈ S, δ*(n:ℝ) ≤ ((partners A s).card:ℝ)) →
      ∃ (B F W : Family), B ⊆ A ∧ W ⊆ F ∧ F ⊆ S ∧
        (B.card:ℝ) ≤ C*(δ^5)⁻¹*Real.sqrt n ∧
        (∀ s ∈ S\W, CoversSum B s) ∧
        (∀ s ∈ F, ((residualPartners A R s).card:ℝ) ≤ δ*n/8) ∧
        ∀ s ∈ W, ∀ X ∈ activePieces A P s (δ/8), ∀ Y ∈ activePieces A P s (δ/8),
          let SX := F.filter fun t => X ∈ activePieces A P t (δ/8)
          let SY := F.filter fun t => Y ∈ activePieces A P t (δ/8)
          (n:ℝ)/(Real.log n)^(4*a+12) < (((SX∩SY)-(SX∩SY)).card:ℝ) := by
  classical
  let C₀ : ℝ := 16000*8^5
  refine ⟨2*C₀,by norm_num [C₀],?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Llarge := hlim.eventually_ge_atTop (1:ℝ)
  have epow := hlim.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<5/9)).eventually_ge_atTop (4*8^4))
  filter_upwards [sparse_repair_cover_balanced_eventually 7,
    sparse_repair_cover_balanced_eventually (4*a+12),Llarge,epow,
    eventually_ge_atTop (1:ℕ)] with n ev₀ ev₁ L1 ep n1
    δ δ0 δ1 δlog A S R P hn hR pieces energy popular
  let ξ := δ/8
  have ξ0 : 0 < ξ := by unfold ξ; positivity
  have ξ1 : ξ ≤ 1 := by unfold ξ; linarith
  let L : ℝ := Real.log n
  let x : ℝ := n
  have x0 : 0 < x := Nat.cast_pos.mpr (by omega)
  change 1 ≤ L at L1
  have L0 : 0 < L := by linarith
  obtain ⟨cut,inv4⟩ := section4_uniform_delta_lower L δ L0 δ0 δlog
  have hcut : L^(-1/9:ℝ)/8 ≤ ξ :=
    div_le_div_of_nonneg_right cut (by norm_num)
  have hcut' : L^(-1/9:ℝ)/8 ≤ δ := hcut.trans (by dsimp [ξ]; linarith)
  have kL : 4/ξ^4 ≤ L := by
    calc
      _ = (4*8^4)*(δ⁻¹)^4 := by dsimp [ξ]; field_simp [δ0.ne']
      _ ≤ L^(5/9:ℝ)*L^(4/9:ℝ) := mul_le_mul ep inv4 (by positivity) (by positivity)
      _ = L := by rw [← Real.rpow_add L0,show (5/9:ℝ)+4/9=1 by norm_num,Real.rpow_one]
  have expSqrt : Real.exp (L/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos x0]
    congr 1
    change L/2 = L*(1/2)
    ring
  let S₀ := S.filter fun s => ξ*x ≤ (residualPartners A R s).card
  let F := S\S₀
  let θ := ξ^2*x/2
  obtain ⟨E,_,eSize,contain⟩ := residual_popular_difference_pool A R θ (x^3/L^8) (by positivity) energy
  have es : (E.card:ℝ) ≤ x/L^7 := by
    have H : x^3/L^8/θ^2 = (4/ξ^4)*x/L^8 := by
      unfold θ
      field_simp [x0.ne',ξ0.ne',L0.ne']
      ring
    rw [H] at eSize
    refine eSize.trans ?_
    calc
      _ ≤ L*x/L^8 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kL x0.le) (by positivity)
      _ = _ := by field_simp [L0.ne']; ring
  obtain ⟨B₀,b₀,s₀,f₀⟩ := ev₀ A S₀ E (residualPartners A R) ξ hcut ξ1 hn
    (fun s _ a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,hR (mem_filter.mp ha).2⟩)
    (fun s hs => by rw [hn]; exact (mem_filter.mp hs).2)
    (fun s _ t _ H => contain s t (by rwa [hn] at H)) es
  have size₀ : (B₀.card:ℝ) ≤ C₀*(δ⁻¹)^5*Real.sqrt n := by
    have pay := sparse_repair_uniform_payment L ξ δ 7 L1 δ0 le_rfl (by norm_num)
    exact s₀.trans (pay.trans_eq (congrArg (C₀*(δ⁻¹)^5* ·) expSqrt))
  let H := x/L^(4*a+12)
  let cost := 16000*(δ⁻¹)^5*(Real.exp (L/2)/L^(((4*a+12:ℕ):ℝ)/2)*L^3)
  obtain ⟨B₁,b₁,W,ws,s₁,f₁,large⟩ :=
    remove_small_active_pairs A F P ξ H cost (by unfold cost; positivity) (by
      intro X _ Y _ SX SY G hG
      apply ev₁ A G (G-G) (partners A) δ hcut' δ1 hn (fun _ _ => Subset.rfl)
      · intro s hs
        rw [hn]
        exact popular s ((mem_sdiff.mp ((mem_filter.mp (mem_inter.mp hs).1).1)).1)
      · intro s hs t ht _
        exact sub_mem_sub hs ht
      · exact hG)
  have size₁ : (B₁.card:ℝ) ≤ C₀*(δ⁻¹)^5*Real.sqrt n := by
    have pow_le : (P.card:ℝ)^2 ≤ L^(2*a) := by
      rw [mul_comm 2 a,pow_mul]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) pieces 2
    have pay := sparse_repair_uniform_pair_payment L δ δ a L1 δ0 (by linarith)
    exact s₁.trans ((mul_le_mul_of_nonneg_right pow_le (by unfold cost; positivity)).trans
      (pay.trans_eq (congrArg (C₀*(δ⁻¹)^5* ·) expSqrt)))
  refine ⟨B₀∪B₁,F,W,union_subset b₀ b₁,ws,sdiff_subset,?_,?_,?_,large⟩
  · have c : ((B₀∪B₁).card:ℝ) ≤ (B₀.card:ℝ)+B₁.card := by exact_mod_cast card_union_le B₀ B₁
    rw [← inv_pow]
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

