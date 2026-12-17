import PSCCBias
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory
namespace PSCC

/-- A measurable finite block selected by a Haar-translated coordinate is
independent of the entire base outcome, also for block-dependent payoffs. -/
theorem haar_bias_block_payoff {Ω G ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (base : Ω → G) (block : G → ι) (f : Ω → ι → ℝ)
    (hb : Measurable base) (hm : ∀ i, MeasurableSet (block ⁻¹' {i}))
    (hf : ∀ i, Measurable (fun ω => f ω i))
    (M : ℝ) (hM : ∀ ω i, ‖f ω i‖ ≤ M) :
    (∫ p : Ω × G, f p.1 (block (base p.1+p.2)) ∂(μ.prod ν)) =
      ∑ i, ν.real (block ⁻¹' {i}) * (∫ ω, f ω i ∂μ) := by
  classical
  let ρ := μ.prod ν
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let C (i : ι) : Set (Ω × G) := {p | block (base p.1+p.2) = i}
  let H (i : ι) := (C i).indicator (fun p : Ω × G => f p.1 i)
  have hc (i : ι) : MeasurableSet (C i) :=
    (hm i).preimage ((hb.comp measurable_fst).add measurable_snd)
  have hI (i : ι) : Integrable (H i) ρ := by
    refine Integrable.mono' (integrable_const M) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((hf i).comp measurable_fst).indicator (hc i)).aestronglyMeasurable
    · by_cases hi : p ∈ C i
      · simpa [H, Set.indicator_of_mem hi] using hM p.1 i
      · have nonneg := (norm_nonneg (f p.1 i)).trans (hM p.1 i)
        simpa [H, Set.indicator_of_not_mem hi] using nonneg
  have F : (fun p : Ω × G => f p.1 (block (base p.1+p.2))) = fun p => ∑ i, H i p := by
    funext p
    symm
    rw [Finset.sum_eq_single (block (base p.1+p.2))]
    · simp [H,C]
    · intro i _ hi
      have hh : p ∉ C i := fun h => hi h.symm
      simp [H, Set.indicator_of_not_mem hh]
    · simp
  rw [F,integral_finset_sum _ (fun i _ => hI i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_prod (H i) (hI i)]
  have inner (ω : Ω) : (∫ z, H i (ω,z) ∂ν) =
      ν.real (block ⁻¹' {i}) * f ω i := by
    let B : Set G := (fun z => base ω+z) ⁻¹' (block ⁻¹' {i})
    have hB : MeasurableSet B := (hm i).preimage (measurable_const.add measurable_id)
    change (∫ z, B.indicator (fun _ => f ω i) z ∂ν) = _
    rw [integral_indicator hB,setIntegral_const,smul_eq_mul]
    unfold Measure.real
    rw [show ν B = ν (block ⁻¹' {i}) from measure_preimage_add ν (base ω) _]
  simp_rw [inner]
  exact integral_const_mul _ _

/-- If every fixed-block payoff has expectation at most ε, then the
payoff in the independently selected Haar block also has expectation at most ε. -/
theorem haar_bias_block_payoff_le {Ω G ι : Type*} [Fintype ι]
    [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (base : Ω → G) (block : G → ι) (f : Ω → ι → ℝ)
    (hb : Measurable base) (hm : ∀ i, MeasurableSet (block ⁻¹' {i}))
    (hf : ∀ i, Measurable (fun ω => f ω i))
    (M : ℝ) (hM : ∀ ω i, ‖f ω i‖ ≤ M)
    (ε : ℝ) (hε : ∀ i, (∫ ω, f ω i ∂μ) ≤ ε) :
    (∫ p : Ω × G, f p.1 (block (base p.1+p.2)) ∂(μ.prod ν)) ≤ ε := by
  have hn : (∑ i, ν.real (block ⁻¹' {i})) = 1 := by
    symm
    simpa using haar_bias_block_payoff μ ν base block (fun _ _ => (1:ℝ)) hb hm
      (fun _ => measurable_const) 1 (fun _ _ => by simp)
  rw [haar_bias_block_payoff μ ν base block f hb hm hf M hM]
  calc
    _ ≤ ∑ i, ν.real (block ⁻¹' {i}) * ε := by
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hε i) ENNReal.toReal_nonneg
    _ = ε := by rw [← Finset.sum_mul,hn,one_mul]

end PSCC

