import PSCCGraphAsymptotic
import PSCCShortLocalization
import PSCCRepair

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- The manuscript's local covering lemma (Sections 2–3), isolated as a
    proposition so that dependencies never masquerade as a proof of it. -/
def LocalCover : Prop :=
  ∀ (K η : ℝ), 1 ≤ K → 0 < η → η < 1 → ∃ D : ℝ, 0 < D ∧
    ∀ (A C T Q W : Family), A.Nonempty → C ⊆ A → T.Nonempty → Q.Nonempty → W.Nonempty →
      (∀ s ∈ T, η*A.card ≤ reps C A s) →
      ((C-Q).card:ℝ) ≤ K*A.card →
      ((T-Q).card:ℝ) ≤ K*A.card →
      ((A.card:ℝ)^(99/100:ℝ)) ≤ Q.card →
      ((A.card:ℝ)^(99/100:ℝ)) ≤ W.card →
      ((Q+W).card:ℝ) ≤ 2*Q.card →
      ∃ V ⊆ A, (V.card:ℝ) ≤ D*Real.sqrt A.card ∧ ∀ s ∈ T, CoversSum V s

/-- Asymptotic conclusion of Section 5 with a fixed shortness exponent. -/
def ShortIntervalCover (b : ℕ) (δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (A S : Family) (m : ℕ),
    A.card = n → (m:ℝ) ≤ (n:ℝ)*(Real.log n)^b →
    (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
    (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
    (∀ s ∈ S, δ*n ≤ ((partners A s).card:ℝ)) →
    ∃ B ⊆ A, (B.card:ℝ) ≤ K*Real.sqrt n ∧ ∀ s ∈ S, CoversSum B s

/-- Exact dependency for paying one of the two graph-exception families. -/
def ShortExceptionPayment (b : ℕ) (I δ : ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (A T E : Family) (m : ℤ),
    A.card = n → 0 ≤ m → (m:ℝ) ≤ (n:ℝ)*(Real.log n)^b →
    (∀ a ∈ A, 0 ≤ a ∧ a ≤ m) →
    (∀ s ∈ T, 0 ≤ s ∧ s ≤ 2*m) →
    (∀ s ∈ T, ∀ t ∈ T, s-t ∈ E ↔ t-s ∈ E) →
    (∀ U ⊆ T, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) → (U.card:ℝ) ≤ I) →
    (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^(2*b+14) →
    (∀ s ∈ T, δ*(n:ℝ) ≤ ((partners A s).card:ℝ)) →
    ∃ V ⊆ A, (V.card:ℝ) ≤ K*Real.sqrt n ∧ ∀ s ∈ T, CoversSum V s

theorem short_interval_cover_of_local_and_exception (b : ℕ) (δ : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (localCover : LocalCover)
    (hGraph :
      let e := δ/100
      let κ := e^2/1000
      ShortExceptionPayment b ((e^2/16-κ)⁻¹) δ) :
    ShortIntervalCover b δ := by
  let e := δ/100
  let κ := e^2/1000
  let τ := δ^2/64
  let I := (e^2/16-κ)⁻¹
  let K := max 1 (max (2/τ) (2/δ))
  obtain ⟨D,hD,localP⟩ := localCover K (δ/2) (le_max_left _ _) (by positivity) (by linarith)
  obtain ⟨G,hG,G₀⟩ := hGraph
  obtain ⟨n₀,h₀⟩ := short_interval_localization δ δ0 δ1 b
  refine ⟨D+G+G,by positivity,?_⟩
  have large : ∀ᶠ n : ℕ in atTop, n₀ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop n₀
  filter_upwards [G₀,large,eventually_ge_atTop (1:ℕ)] with n ev hn hn1 A S m hnA hm hA hS hpop
  have hAn : A.Nonempty := card_pos.mp (by omega)
  have short : (m:ℝ) ≤ (A.card:ℝ)*(Real.log A.card)^b := by rwa [hnA]
  have pop : ∀ s ∈ S, δ*A.card ≤ ((partners A s).card:ℝ) := by simpa [hnA] using hpop
  obtain ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,esize,even,bb₁,bb₂,tp,cd,td,dbl,qs,ws⟩ :=
    h₀ A S m (by rwa [hnA]) short hA hS pop
  have ep : (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^(2*b+14) := by simpa [hnA] using esize
  have pay (U : Family) (us : U ⊆ S)
      (bb : ∀ X ⊆ U, (∀ s ∈ X, ∀ t ∈ X, s ≠ t → s-t ∉ E) →
        (X.card:ℝ) ≤ I) :
      ∃ V ⊆ A, (V.card:ℝ) ≤ G*Real.sqrt n ∧ ∀ s ∈ U, CoversSum V s :=
    ev A U E m hnA (Int.natCast_nonneg _) hm hA (fun x hx => hS x (us hx))
      (fun s hs t ht => even s (us hs) t (us ht)) bb ep (fun s hs => hpop s (us hs))
  obtain ⟨B₁,hB₁,c₁,f₁⟩ := pay E₁ es₁ bb₁
  obtain ⟨B₂,hB₂,c₂,f₂⟩ := pay E₂ es₂ bb₂
  have good : ∃ V ⊆ A, (V.card:ℝ) ≤ D*Real.sqrt n ∧ ∀ s ∈ T, CoversSum V s := by
    by_cases hT : T.Nonempty
    · have hpos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hAn)
      have nq : Q.Nonempty := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hpos _).trans_le qs))
      have nw : W.Nonempty := card_pos.mp (Nat.cast_pos.mp ((Real.rpow_pos_of_pos hpos _).trans_le ws))
      have hc : ((C-Q).card:ℝ) ≤ K*A.card := cd.trans ((by ring :
        2*(A.card:ℝ)/τ = (2/τ)*A.card).le.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hpos.le))
      have ht : ((T-Q).card:ℝ) ≤ K*A.card := td.trans ((by ring :
        2*(A.card:ℝ)/δ = (2/δ)*A.card).le.trans
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hpos.le))
      obtain ⟨V,hV,cV,fV⟩ := localP A C T Q W hAn csub hT nq nw
        (fun s hs => by simpa only [div_mul_eq_mul_div] using tp s hs) hc ht qs ws dbl
      exact ⟨V,hV,by simpa only [hnA] using cV,fV⟩
    · refine ⟨∅,empty_subset _,by simp [mul_nonneg hD.le],?_⟩
      intro s hs
      exact False.elim (hT ⟨s,hs⟩)
  obtain ⟨V,hV,cV,fV⟩ := good
  refine ⟨(V∪B₁)∪B₂,union_subset (union_subset hV hB₁) hB₂,?_,?_⟩
  · have hh : (((V∪B₁)∪B₂).card:ℝ) ≤ (V.card:ℝ)+B₁.card+B₂.card := by
      exact_mod_cast (card_union_le (V∪B₁) B₂).trans (Nat.add_le_add_right (card_union_le V B₁) _)
    linarith only [hh,cV,c₁,c₂]
  · intro s hs
    by_cases h₁ : s ∈ E₁
    · exact coversSum_of_subset (subset_union_right.trans subset_union_left) (f₁ s h₁)
    by_cases h₂ : s ∈ E₂
    · exact coversSum_of_subset subset_union_right (f₂ s h₂)
    have ht : s ∈ T := by rw [te]; simp [hs,h₁,h₂]
    exact coversSum_of_subset (subset_union_left.trans subset_union_left) (fV s ht)

end PSCC

namespace PSCC

/-- All of Section 5 now reduces a short interval to the exact local lemma:
    the exceptional families do not contribute a logarithmic loss. -/
theorem short_interval_cover_of_local (b : ℕ) (δ : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (localCover : LocalCover) :
    ShortIntervalCover b δ := by
  apply short_interval_cover_of_local_and_exception b δ δ0 δ1 localCover
  let e := δ/100
  let κ := e^2/1000
  let I := (e^2/16-κ)⁻¹
  have ep : 0 < e := by dsimp [e]; positivity
  have eb : e ≤ 1 := by dsimp [e]; linarith
  have gp : 0 < e^2/16-κ := by dsimp [κ]; nlinarith only [sq_pos_of_pos ep]
  have hI : 1 ≤ I := (one_le_inv₀ gp).mpr (by
    have H := pow_le_pow_left₀ ep.le eb 2
    dsimp [κ]
    nlinarith only [H])
  exact short_exceptional_graph_cover b I δ hI δ0 δ1

end PSCC
