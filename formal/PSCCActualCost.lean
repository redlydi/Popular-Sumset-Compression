import PSCCRunMeas
import PSCCPlacementCost
import Mathlib.MeasureTheory.Integral.Prod

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal Pointwise

attribute [local instance] Real.fact_zero_lt_one

/-- Expected cost of the actual one-run output under the genuine
    product of the aligned-frequency law, the two biases and root seed. -/
theorem paperPlacementList_mean_size {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (D a : ℕ)
    (hfirst : m i₀ = 2^D*a) (hm : ∀ i, 2 ≤ m i)
    (A C S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (hCA : C ⊆ A) (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (arrive : ∀ j < D, X' j+T j ⊆ C) (top : X D+T D ⊆ C)
    (P K n : ℝ) (P0 : 0 ≤ P) (K0 : 0 ≤ K) (n0 : 0 ≤ n)
    (nonroot : ∀ j < D, ((T j).card:ℝ) ≤ P*((j:ℝ)+1))
    (targets : ((diff S Q).card:ℝ) ≤ K*n)
    (fail : ∀ j < D, ((E j).card:ℝ) ≤ n*Real.exp (-2*((j:ℝ)+1)))
    (μ : Measure (TorusVec d)) [IsProbabilityMeasure μ] :
    letI : MeasurableSpace (RootSeed (X D)) := ⊤
    let r : Fin d → ℝ := fun i => (1/(m i:ℝ))/(100*(d:ℝ))
    let σ := (((μ.prod volume).prod volume).prod (rootSeedLaw (X D)))
    let M : ℝ := (∏ i, (m i:ℝ))
    (∫ z : PlacementSample d (X D),
      ((paperPlacementList i₀ m D a A S Q (X D) E T u r z.1.1.1 z.1.1.2 z.1.2 z.2).card:ℝ) ∂σ) ≤
      (((T D).card:ℝ)/(2:ℝ)^D+4*P)*M+Real.exp (1/25)*n/M*(K+2/(1-2*Real.exp (-2))) := by
  classical
  let G := TorusVec d
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  let ν : Measure G := volume
  letI : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)))
    infer_instance
  let ρ := μ.prod ν
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  letI : MeasurableSpace (RootSeed (X D)) := ⊤
  letI : IsProbabilityMeasure (rootSeedLaw (X D)) := rootSeedLaw_probability (X D)
  intro r σ M
  let k := ((T D).card:ℝ)
  let d1 : 0 < d := i₀.isLt |> (Nat.zero_le i₀.val).trans_lt
  let w (i : Fin d) := (1:ℝ)/m i
  have mp (i : Fin d) : 0 < (m i:ℝ) := Nat.cast_pos.mpr (by have := hm i; omega)
  have m2 (i : Fin d) : (2:ℝ) ≤ m i := by exact_mod_cast hm i
  have dr : (1:ℝ) ≤ d := by exact_mod_cast d1
  have hW (i : Fin d) : 0 ≤ w i+4*r i ∧ w i+4*r i ≤ 1 := by
    refine ⟨by unfold w r; positivity,?_⟩
    have H := (div_le_div_of_nonneg_left (by positivity : 0 ≤ w i)
      (by norm_num : (0:ℝ) < 100) (by linarith only [dr] : (100:ℝ) ≤ 100*d))
    have L : w i ≤ 1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (m2 i)
    change r i ≤ w i/100 at H
    linarith only [H,L]
  let V := torusBaseBox d w r
  let Y := paperPartnerCandidates S Q E u
  let W (α : G) := paperPartnerWindows V (fun j => torusFreqHom α (u j))
  let second (z : G × G) := sharedPartnerList (torusFreqHom z.1) z.2 A Y T (W z.1) D
  let secondCard (z : G × G) : ℝ := (second z).card
  let f₂ (z : (G×G)×G) : ℝ := secondCard (z.1.1,z.2)
  let full (z : PlacementSample d (X D)) : ℝ :=
    (paperPlacementList i₀ m D a A S Q (X D) E T u r z.1.1.1 z.1.1.2 z.1.2 z.2).card
  let bound1 := (k/(2:ℝ)^D+4*P)*M
  let bound2 := Real.exp (1/25)*n/M*(K+2/(1-2*Real.exp (-2)))
  have Vme := torusBaseBox_measurable d w r hW
  have mp' : 0 < M := prod_pos fun i _ => mp i
  have prodw : (∏ i, w i) = 1/M := by simp [w,M,prod_inv_distrib]
  have Vsize : ν V ≤ ENNReal.ofReal (Real.exp (1/25)/M) :=
    torusBaseBox_volume_bound d d1 w M mp' (fun i => by unfold w; positivity) prodw
      (fun i => (hW i).2)
  letI : MeasurableSpace Family := ⊤
  letI : MeasurableSingletonClass Family := ⟨fun _ => trivial⟩
  have cardMe : Measurable (fun B : Family => (B.card:ℝ)) := measurable_of_countable _
  have sMe : Measurable secondCard := cardMe.comp (paperSecondList_measurable d A S Q E T u D V Vme)
  have f₂Me : Measurable f₂ := sMe.comp (measurable_fst.fst.prodMk measurable_snd)
  have fullMe : Measurable full :=
    cardMe.comp (paperPlacementList_measurable i₀ m D a A S Q (X D) E T u r hW)
  have fullSub (z : PlacementSample d (X D)) :
      paperPlacementList i₀ m D a A S Q (X D) E T u r z.1.1.1 z.1.1.2 z.1.2 z.2 ⊆ A :=
    paperPlacementList_subset i₀ m D a A C S Q X X' E T u r z.1.1.1 z.1.1.2 z.1.2 z.2 hCA sub link arrive top
  have sSub (z : G × G) : second z ⊆ A := by
    intro x hx
    obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
    exact (pickPartners_spec A _ (T j)).1 hx
  have sBound (z : G × G) : ‖secondCard z‖ ≤ (A.card:ℝ) := by
    unfold secondCard
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (card_le_card (sSub z))
  haveI : IsProbabilityMeasure σ := by
    change IsProbabilityMeasure ((ρ.prod ν).prod (rootSeedLaw (X D)))
    infer_instance
  have f₂int : Integrable f₂ (ρ.prod ν) :=
    (integrable_const (A.card:ℝ)).mono' f₂Me.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sBound (z.1.1,z.2))
  have all₂ : ∀ α : G, (∫ ζ, secondCard (α,ζ) ∂ν) ≤ bound2 := by
    intro α
    exact paperPartner_mean_budget ν (torusFreqHom α) A S Q E T u D V Vme n M K (Real.exp (1/25))
      n0 mp' K0 (Real.exp_nonneg _) Vsize targets fail
      (sMe.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have mean₂ : (∫ z, f₂ z ∂ρ.prod ν) ≤ bound2 := by
    rw [integral_prod f₂ f₂int]
    refine (integral_mono f₂int.integral_prod_left (integrable_const bound2)
      (fun z => all₂ z.1)).trans_eq (by simp)
  have fullInt : Integrable full σ := by
    refine (integrable_const (A.card:ℝ)).mono' fullMe.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    unfold full
    rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    exact Nat.cast_le.mpr (card_le_card (fullSub z))
  have blockCount : (Fintype.card (TorusBlocks i₀ m a):ℝ)*(2:ℝ)^D ≤ M := by
    have H := blockGrid_card d i₀ m (2^D) a hfirst
    have HH : (2:ℝ)^D*(Fintype.card (TorusBlocks i₀ m a):ℝ) = M := by
      unfold M
      exact_mod_cast H
    linarith only [HH]
  have pt (z : PlacementSample d (X D)) : full z ≤ bound1+f₂ z.1 := by
    have h := firstList_binary_budget (univ : Finset (TorusBlocks i₀ m a))
      (chosenBlockRoot i₀ m (2^D) a (X D) r z.1.1.1 z.1.1.2 z.2) u T D k P M P0
      (Nat.cast_nonneg _) (by simpa using blockCount) nonroot le_rfl
    have H : full z ≤
        (((univ : Finset (TorusBlocks i₀ m a)).biUnion fun b =>
          blockFirstList u T (chosenBlockRoot i₀ m (2^D) a (X D) r
            z.1.1.1 z.1.1.2 z.2 b) D).card:ℝ) + f₂ z.1 := by
      unfold full paperPlacementList f₂ secondCard second
      exact_mod_cast card_union_le _ _
    exact H.trans (add_le_add_right h _)
  have i₂ : Integrable (fun z : PlacementSample d (X D) => f₂ z.1) σ :=
    (integrable_const (A.card:ℝ)).mono' (f₂Me.comp measurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => sBound (z.1.1.1,z.1.2))
  have H := integral_mono fullInt ((integrable_const bound1).add i₂) pt
  change _ ≤ ∫ z : PlacementSample d (X D), bound1+f₂ z.1 ∂σ at H
  rw [integral_add (integrable_const bound1) i₂,integral_const] at H
  have hσ : σ.real Set.univ = 1 := by simp [Measure.real]
  rw [hσ,one_smul] at H
  have eq : (∫ z : PlacementSample d (X D), f₂ z.1 ∂σ) = ∫ z, f₂ z ∂ρ.prod ν := by
    change (∫ z : PlacementSample d (X D), f₂ z.1 ∂((ρ.prod ν).prod (rootSeedLaw (X D)))) = _
    rw [integral_fun_fst]
    simp [Measure.real]
  rw [eq] at H
  exact H.trans (add_le_add_left mean₂ _)

end PSCC
