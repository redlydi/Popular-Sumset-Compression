import PSCCUniformLocal
import PSCCUniformGraph
import PSCCUniformRepeat
import PSCCUniformLocalization

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- The uniform version of the short interval construction in manuscript §5. -/
theorem paper_uniform_short_interval_cover (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (Δ : ℝ) (A S : Family) (m : ℕ),
      (Real.log (n:ℝ))^(-2/17:ℝ) ≤ Δ → Δ ≤ 1 → A.card = n →
      (m:ℝ) ≤ (n:ℝ)*(Real.log n)^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
      (∀ s ∈ S, Δ*n ≤ ((partners A s).card:ℝ)) →
      ∃ B ⊆ A, (B.card:ℝ) ≤ C*Δ^(-7/2:ℝ)*(Real.log (2/Δ))^2*Real.sqrt n ∧
        ∀ s ∈ S, CoversSum B s := by
  obtain ⟨G,hG,G₀⟩ := uniform_short_exceptional_graph_cover b 200000 (by norm_num)
  obtain ⟨n₀,h₀⟩ := uniform_short_interval_localization b
  let C₀ : ℝ := 25016*(50000000+1)
  refine ⟨C₀+8*G,by positivity,?_⟩
  have large : ∀ᶠ n : ℕ in atTop, n₀ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop n₀
  filter_upwards [G₀,large,eventually_ge_atTop (2:ℕ),paper_local_uniform_placement_trial]
    with n ev hn hn2 localP Δ A S m Δlow Δ1 hnA hm hA hS hpop
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : 0 < (n:ℝ) := by positivity
  have Lpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have Δ0 : 0 < Δ := (Real.rpow_pos_of_pos Lpos _).trans_le Δlow
  have hAn : A.Nonempty := card_pos.mp (by omega)
  let η := paperUniformEta Δ
  let K := paperUniformK Δ
  let τ := Δ^2/64
  let e := Δ/100
  let κ := e^2/1000
  let I := (200000:ℝ)*Δ⁻¹^2
  obtain ⟨I1,hi⟩ := uniform_exceptional_independence_calibration Δ Δ0 Δ1
  have short : (m:ℝ) ≤ (A.card:ℝ)*(Real.log A.card)^b := by rwa [hnA]
  have pop : ∀ s ∈ S, Δ*A.card ≤ ((partners A s).card:ℝ) := by simpa [hnA] using hpop
  obtain ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,esize,even,bb₁,bb₂,tp,cd,td,dbl,qs,ws⟩ :=
    h₀ A S m Δ (by rwa [hnA]) (by rwa [hnA]) Δ1 short hA hS pop
  have ep : (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^(2*b+14) := by simpa [hnA] using esize
  have pay (U : Family) (us : U ⊆ S)
      (bb : ∀ X ⊆ U, (∀ s ∈ X, ∀ t ∈ X, s ≠ t → s-t ∉ E) →
        (X.card:ℝ) ≤ ((e^2/16-κ)⁻¹)) :
      ∃ V ⊆ A, (V.card:ℝ) ≤ G*Real.sqrt n ∧ ∀ s ∈ U, CoversSum V s :=
    ev I Δ I1 Δ0 Δ1 Δlow le_rfl A U E m hnA (Int.natCast_nonneg _) hm hA
      (fun x hx => hS x (us hx)) (fun s hs t ht => even s (us hs) t (us ht))
      (fun X hX hs => (bb X hX hs).trans hi) ep (fun s hs => hpop s (us hs))
  obtain ⟨B₁,hB₁,c₁,f₁⟩ := pay E₁ es₁ bb₁
  obtain ⟨B₂,hB₂,c₂,f₂⟩ := pay E₂ es₂ bb₂
  let z := Real.log (2/Δ)
  have zLo : 1/2 ≤ z := by
    have H := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [Real.log_inv] at H
    have T := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      ((le_div_iff₀ Δ0).mpr (by linarith : 2*Δ ≤ 2) : (2:ℝ) ≤ 2/Δ)
    norm_num at H
    exact (by linarith : (1/2:ℝ) ≤ Real.log 2).trans T
  have r1 : 1 ≤ Δ^(-7/2:ℝ) := by
    rw [← Real.rpow_zero Δ]
    exact Real.rpow_le_rpow_of_exponent_ge Δ0 Δ1 (by norm_num)
  have good : ∃ V ⊆ A, (V.card:ℝ) ≤ C₀*Δ^(-7/2:ℝ)*z^2*Real.sqrt n ∧ ∀ s ∈ T, CoversSum V s := by
    by_cases hT : T.Nonempty
    · have hpos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hAn)
      have nq : Q.Nonempty := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hpos _).trans_le qs))
      have nw : W.Nonempty := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hpos _).trans_le ws))
      have hc : ((C-Q).card:ℝ) ≤ K*A.card := cd.trans_eq (by unfold K paperUniformK; ring)
      have ht : ((T-Q).card:ℝ) ≤ (2/Δ)*A.card := td.trans_eq (by ring)
      have popC : ∀ s ∈ T, η*A.card ≤ reps C A s := by
        intro s hs
        convert tp s hs using 1
        unfold η paperUniformEta; ring
      obtain ⟨w,weight,unit,cost,miss⟩ :=
        localP Δ Δlow Δ1 A C T Q W hnA hAn csub hT nq nw popC hc ht qs ws dbl
      have targets : (T.card:ℝ) ≤ 2*(n:ℝ)/Δ := by
        obtain ⟨q,hq⟩ := nq
        have hh : T.card ≤ (T-Q).card :=
          card_le_card_of_injOn (fun s => s-q)
            (fun s hs => Finset.mem_sub.mpr ⟨s,hs,q,hq,rfl⟩)
            (fun s _ t _ he => by change s-q=t-q at he; omega)
        exact (Nat.cast_le.mpr hh).trans (ht.trans_eq (by rw [hnA]; ring))
      have full (s : ℤ) (hs : s ∈ T) : CoversSum A s := by
        have hp := (mul_pos (show 0 < η by unfold η paperUniformEta; positivity) hpos).trans_le (popC s hs)
        obtain ⟨c,hc⟩ := card_pos.mp (Nat.cast_pos.mp hp)
        obtain ⟨hcC,hcA⟩ := mem_filter.mp hc
        exact ⟨c,csub hcC,s-c,hcA,by omega⟩
      obtain ⟨V,hV,size,cover⟩ := repeat_cover_and_repair w A T Subtype.val
        _ _ (paperUniformRounds Δ) weight unit (fun z => mem_powerset.mp z.property)
        full cost miss
      exact ⟨V,hV,size.trans (paper_uniform_repeat_numeric n Δ 50000000 T.card hn1 Δ0 Δ1
        (by norm_num) (Nat.cast_nonneg _) targets),cover⟩
    · refine ⟨∅,empty_subset _,?_,?_⟩
      · simp only [card_empty,Nat.cast_zero]; positivity
      · intro s hs; exact False.elim (hT ⟨s,hs⟩)
  obtain ⟨V,hV,cV,fV⟩ := good
  refine ⟨(V∪B₁)∪B₂,union_subset (union_subset hV hB₁) hB₂,?_,?_⟩
  · have hh : (((V∪B₁)∪B₂).card:ℝ) ≤ (V.card:ℝ)+B₁.card+B₂.card := by
      exact_mod_cast (card_union_le (V∪B₁) B₂).trans (Nat.add_le_add_right (card_union_le V B₁) _)
    have z2 : (1/4:ℝ) ≤ z^2 := by nlinarith only [zLo,sq_nonneg (z-1/2)]
    have absorb : (1/4:ℝ) ≤ Δ^(-7/2:ℝ)*z^2 :=
      by simpa only [one_mul] using mul_le_mul r1 z2 (by norm_num) (by positivity)
    change _ ≤ (C₀+8*G)*Δ^(-7/2:ℝ)*z^2*Real.sqrt n
    have hb := mul_le_mul_of_nonneg_right absorb (show 0 ≤ 8*G*Real.sqrt n by positivity)
    linarith only [hh,cV,c₁,c₂,hb]
  · intro s hs
    by_cases h₁ : s ∈ E₁
    · exact coversSum_of_subset (subset_union_right.trans subset_union_left) (f₁ s h₁)
    by_cases h₂ : s ∈ E₂
    · exact coversSum_of_subset subset_union_right (f₂ s h₂)
    have ht : s ∈ T := by rw [te]; simp [hs,h₁,h₂]
    exact coversSum_of_subset (subset_union_left.trans subset_union_left) (fV s ht)

end PSCC
