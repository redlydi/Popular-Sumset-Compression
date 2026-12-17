import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace PSCC

/-- If each next axis has conditional failure cost at most δᵢ on the
prefix that has succeeded, the chance of any failure is at most ∑ δᵢ.
Conditional cost is stated multiplicatively, so null prefixes need no
separate choice of conditional probability. -/
theorem axes_first_failure_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (success : ℕ → Set Ω) (δ : ℕ → ℝ≥0∞) (d : ℕ)
    (start : success 0 = univ)
    (nested : ∀ i < d, success (i+1) ⊆ success i)
    (step : ∀ i < d, μ (success i \ success (i+1)) ≤ δ i * μ (success i)) :
    μ (success d)ᶜ ≤ ∑ i ∈ range d, δ i := by
  induction d with
  | zero => simp [start]
  | succ d ih =>
    have hprefix := ih
      (fun i hi => nested i (Nat.lt_succ_of_lt hi))
      (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have haxis : μ (success d \ success (d+1)) ≤ δ d := by
      calc
        _ ≤ δ d * μ (success d) := step d (Nat.lt_succ_self _)
        _ ≤ δ d * 1 := by
          apply mul_le_mul_left'
          calc
            μ (success d) ≤ μ univ := measure_mono (subset_univ _)
            _ = 1 := measure_univ
        _ = δ d := mul_one _
    have hsets : (success (d+1))ᶜ = (success d)ᶜ ∪ (success d \ success (d+1)) := by
      ext w
      constructor
      · intro hw
        by_cases h : w ∈ success d
        · exact Or.inr ⟨h,hw⟩
        · exact Or.inl h
      · rintro (hw | hw)
        · exact fun h => hw (nested d (Nat.lt_succ_self _) h)
        · exact hw.2
    rw [hsets, sum_range_succ]
    exact (measure_union_le _ _).trans (add_le_add hprefix haxis)

/-- Uniform local cost along d axes. -/
theorem axes_first_failure_bound_uniform {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (success : ℕ → Set Ω)
    (ε : ℝ≥0∞) (d : ℕ) (start : success 0 = univ)
    (nested : ∀ i < d, success (i+1) ⊆ success i)
    (step : ∀ i < d, μ (success i \ success (i+1)) ≤ ε * μ (success i)) :
    μ (success d)ᶜ ≤ (d : ℝ≥0∞) * ε := by
  have h := axes_first_failure_bound μ success (fun _ => ε) d start nested step
  simpa only [sum_const, card_range, nsmul_eq_mul] using h

/-- A measurable first-failure event is supported on earlier successful
prefixes. If each section has fresh-axis measure at most ε, Fubini gives
the multiplicative local bound without ever conditioning on a null prefix. -/
theorem axes_product_failure_bound {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] (μ : Measure Ω) (ν : Measure Γ) [SFinite ν]
    (good : Set Ω) (bad : Set (Ω × Γ)) (ε : ℝ≥0∞)
    (hg : MeasurableSet good) (hb : MeasurableSet bad)
    (support : bad ⊆ good ×ˢ univ)
    (sections : ∀ x ∈ good, ν (Prod.mk x ⁻¹' bad) ≤ ε) :
    (μ.prod ν) bad ≤ ε * μ good := by
  rw [Measure.prod_apply hb]
  calc
    _ ≤ ∫⁻ x, good.indicator (fun _ => ε) x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ good
      · simpa only [indicator_of_mem hx] using sections x hx
      · have hempty : Prod.mk x ⁻¹' bad = (∅ : Set Γ) := by
          apply Set.eq_empty_iff_forall_not_mem.mpr
          intro y hy
          exact hx (support hy).1
        change ν (Prod.mk x ⁻¹' bad) ≤ good.indicator (fun _ => ε) x
        rw [hempty, measure_empty, indicator_of_not_mem hx]
    _ = _ := lintegral_indicator_const hg ε

/-- Conditioning a fresh axis on a positive alignment event multiplies
a failure bound by at most the reciprocal of its alignment mass. -/
theorem axes_normalized_restrict_bound {Γ : Type*} [MeasurableSpace Γ]
    (ν : Measure Γ) (align bad : Set Γ) (ε : ℝ≥0∞) (hb : ν bad ≤ ε) :
    ((ν align)⁻¹ • ν.restrict align) bad ≤ (ν align)⁻¹ * ε := by
  rw [Measure.smul_apply, smul_eq_mul]
  exact mul_le_mul_left' ((Measure.restrict_le_self (s := align) (μ := ν)) bad |>.trans hb) _

theorem axes_normalized_restrict_univ {Γ : Type*} [MeasurableSpace Γ]
    (ν : Measure Γ) (align : Set Γ) (hn : ν align ≠ 0) (ht : ν align ≠ ∞) :
    ((ν align)⁻¹ • ν.restrict align) univ = 1 := by
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, ENNReal.inv_mul_cancel hn ht]

end PSCC

