import PSCCBernoulli

namespace PSCC

/-- Only the regime above the Bernoulli cutoff remains to obtain the
    simultaneous polynomial bound. -/
def UniformLargeThreshold : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ A : Family, A.Nonempty →
    1 < Real.log A.card*δ^9 →
    ∃ B ⊆ A, (B.card:ℝ) ≤ C*(δ^5)⁻¹*Real.sqrt A.card ∧ Covers A B δ

theorem uniform_bound_of_large_threshold (large : UniformLargeThreshold) : UniformBound := by
  obtain ⟨C,c0,h⟩ := large
  let K := max 6 C
  have K0 : 0 < K := c0.trans_le (le_max_right _ _)
  refine ⟨K,K0,?_⟩
  intro δ hδ hδ1 A hA
  have δp : 0 ≤ (δ^5)⁻¹ := by positivity
  have sr : 0 ≤ Real.sqrt A.card := Real.sqrt_nonneg _
  by_cases small : Real.log A.card*δ^9 ≤ 1
  · obtain ⟨B,hB,cB,cv⟩ := bernoulli_small_threshold A hA δ hδ hδ1.le small
    exact ⟨B,hB,cB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) δp) sr),cv⟩
  · obtain ⟨B,hB,cB,cv⟩ := h δ hδ hδ1 A hA (lt_of_not_ge small)
    exact ⟨B,hB,cB.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) δp) sr),cv⟩

end PSCC
