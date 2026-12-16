import PSCCActualRun
import PSCCActualMiss
import PSCCRootSeedLaw

open Finset MeasureTheory
namespace PSCC

attribute [local instance] Real.fact_zero_lt_one

open Classical in
theorem paperPlacementList_miss_le_rootMiss {d : ℕ} (i₀ : Fin d)
    (m : Fin d → ℕ) (D a : ℕ) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = 2^D*a)
    (A S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (r q : Fin d → ℝ) (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, (D:ℝ)*q i ≤ r i)
    (α β ζ : Fin d → UnitAddCircle) (seed : RootSeed (X D))
    (align : ∀ i, ∀ j < D, ‖(u j) • α i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i)
    (initial : X 0 ⊆ Q) (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (bad : ∀ s ∈ S, ∀ j < D, ∀ y ∈ X' j, fails A (T j) (s-y) → s-y ∈ E j)
    (s : ℤ) (hs : s ∈ S) :
    let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst
      (torusFreqHom α s+β+ζ)
    let U := blockCandidates i₀ m (2^D) a (X D) r α β b
    missIndicator (paperPlacementList i₀ m D a A S Q (X D) E T u r α β ζ seed) s ≤
      rootMiss (X D) seed U (X D ∩ (X D).filter (fun x => fails A (T D) (s-x))) := by
  classical
  intro b U
  have leOne : missIndicator (paperPlacementList i₀ m D a A S Q (X D) E T u r α β ζ seed) s ≤ 1 := by
    unfold missIndicator
    split <;> norm_num
  have rEq : chosenBlockRoot i₀ m (2^D) a (X D) r α β seed b = rootChoice (X D) seed U := rfl
  unfold rootMiss
  cases h : rootChoice (X D) seed U with
  | none => simpa [h] using leOne
  | some x =>
    by_cases bx : fails A (T D) (s-x)
    · have hX : x ∈ X D := (mem_powerset.mp U.property) (chosenBlockRoot_mem seed U x h)
      simpa [h,hX,bx] using leOne
    · have covered := paperPlacementList_cover i₀ m D a hm hfirst A S Q X X' E T u r q
        q0 hq α β ζ seed align initial sub link bad s x hs (rEq.trans h) bx
      simp [h,bx,missIndicator,covered]

open scoped Pointwise

open Classical in
set_option maxHeartbeats 350000 in
/-- The expected physical list misses a target no more often than its
    selected root is absent or bad. This integrates the actual seed law. -/
theorem paper_placement_output_miss {d : ℕ} (i₀ : Fin d)
    (m : Fin d → ℕ) (D a : ℕ) (hm : ∀ i, 0 < m i) (hfirst : m i₀ = 2^D*a)
    (A S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (r q : Fin d → ℝ) (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, (D:ℝ)*q i ≤ r i)
    (μ : Measure (Fin d → UnitAddCircle)) [IsProbabilityMeasure μ]
    (align : ∀ᵐ α ∂μ, ∀ i, ∀ j < D, ‖(u j) • α i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i)
    (initial : X 0 ⊆ Q) (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (bad : ∀ s ∈ S, ∀ j < D, ∀ y ∈ X' j, fails A (T j) (s-y) → s-y ∈ E j)
    (s : ℤ) (hs : s ∈ S) :
    let G := Fin d → UnitAddCircle
    letI : MeasurableSpace (RootSeed (X D)) := ⊤
    let Ω := ((G × G) × G) × RootSeed (X D)
    let F : Ω → ℝ := fun z =>
      missIndicator (paperPlacementList i₀ m D a A S Q (X D) E T u r z.1.1.1 z.1.1.2 z.1.2 z.2) s
    let ρ := (μ.prod volume).prod volume
    let badTop := (X D).filter (fun x => fails A (T D) (s-x))
    Measurable F →
    (∫ z, F z ∂ρ.prod (rootSeedLaw (X D))) ≤
      ∫ p : (G × G) × G,
        paperBlockRootMiss (X D) badTop
          (torusBlockOrigin i₀ m (2^D) a
            (torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst
              (torusFreqHom p.1.1 s+p.1.2+p.2))) r p.1.1 p.1.2 ∂ρ := by
  classical
  intro G Ω F ρ badTop mF
  letI : MeasurableSpace (RootSeed (X D)) := ⊤
  let Ω₀ := (G × G) × G
  let ν : Measure G := volume
  let σ := rootSeedLaw (X D)
  letI : IsProbabilityMeasure σ := rootSeedLaw_probability _
  letI : IsProbabilityMeasure ν := ⟨by
    dsimp [ν,G]
    rw [show (Set.univ : Set (Fin d → UnitAddCircle)) =
      Set.pi Set.univ (fun _ => Set.univ) by simp, volume_pi_pi]
    simp [AddCircle.measure_univ]⟩
  letI : IsProbabilityMeasure ρ := by change IsProbabilityMeasure ((μ.prod ν).prod ν); infer_instance
  letI : IsProbabilityMeasure (ρ.prod σ) := inferInstance
  let B (p : Ω₀) := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst
    (torusFreqHom p.1.1 s+p.1.2+p.2)
  let H (p : Ω₀) := paperBlockRootMiss (X D) badTop
    (torusBlockOrigin i₀ m (2^D) a (B p)) r p.1.1 p.1.2
  have iF : Integrable F (ρ.prod σ) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) mF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    dsimp [F]
    unfold missIndicator
    split <;> simp
  have mH : Measurable H := by
    letI : ∀ i : Fin d, MeasurableSpace (Fin (if i=i₀ then a else m i)) := fun _ => ⊤
    letI (i : Fin d) : MeasurableSingletonClass (Fin (if i=i₀ then a else m i)) :=
      ⟨fun _ => trivial⟩
    have mB : Measurable B := (torusBlockIndex_measurable i₀ m (2^D) a (by positivity) hm hfirst).comp
      ((((torusFreqHom_continuous s).measurable.comp
        (measurable_fst.comp measurable_fst)).add (measurable_snd.comp measurable_fst)).add
        measurable_snd)
    change Measurable (fun p : Ω₀ => paperBlockRootMiss (X D) badTop
      (torusBlockOrigin i₀ m (2^D) a (B p)) r p.1.1 p.1.2)
    let J (z : (G × G) × TorusBlocks i₀ m a) := paperBlockRootMiss (X D)
      badTop (torusBlockOrigin i₀ m (2^D) a z.2) r z.1.1 z.1.2
    have slices (b : TorusBlocks i₀ m a) : Measurable (fun z : G × G => J (z,b)) :=
      paperBlockRootMiss_measurable (X D) badTop (torusBlockOrigin i₀ m (2^D) a b) r
    have hy : Measurable J := measurable_from_prod_countable (f := J) slices
    have mPair : Measurable (fun p : Ω₀ => (p.1,B p)) :=
      (measurable_fst : Measurable (Prod.fst : Ω₀ → G × G)).prodMk mB
    change Measurable (J ∘ fun p : Ω₀ => (p.1,B p))
    exact hy.comp mPair
  have iH : Integrable H ρ :=
    Integrable.mono' (integrable_const (1:ℝ)) mH.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => paperBlockRootMiss_norm_le _ _ _ _ _ _)
  have ae : ∀ᵐ p : Ω₀ ∂ρ, ∀ i, ∀ j < D,
      ‖(u j) • p.1.1 i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i := by
    have g : Measure.QuasiMeasurePreserving (Prod.fst : Ω₀ → G × G) ρ (μ.prod ν) :=
      Measure.quasiMeasurePreserving_fst
    have gg : Measure.QuasiMeasurePreserving (Prod.fst : G × G → G) (μ.prod ν) μ :=
      Measure.quasiMeasurePreserving_fst
    exact (gg.comp g).ae align
  change (∫ z, F z ∂ρ.prod σ) ≤ ∫ p, H p ∂ρ
  rw [integral_prod F iF]
  refine integral_mono_ae iF.integral_prod_left iH ?_
  filter_upwards [ae] with p ha
  rw [rootSeedLaw_integral]
  exact sum_le_sum fun seed _ => mul_le_mul_of_nonneg_left
    (paperPlacementList_miss_le_rootMiss i₀ m D a hm hfirst A S Q X X' E T u r q q0 hq
      p.1.1 p.1.2 p.2 seed ha initial sub link bad s hs) (rootWeight_nonneg _ _)

end PSCC

