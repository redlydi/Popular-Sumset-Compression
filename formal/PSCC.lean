import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Prod

namespace PSCC

abbrev Family := Finset ℤ

def partners (A : Family) (s : ℤ) := A.filter fun x => s - x ∈ A

def Covers (A B : Family) (δ : ℝ) : Prop :=
  ∀ s : ℤ, δ * A.card ≤ ((partners A s).card : ℝ) →
    ∃ x ∈ B, ∃ y ∈ B, x + y = s

def FixedThreshold : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ K : ℝ, 0 < K ∧
    ∀ A : Family, A.Nonempty → ∃ B ⊆ A,
      (B.card : ℝ) ≤ K * Real.sqrt A.card ∧ Covers A B δ

def UniformBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ A : Family, A.Nonempty → ∃ B ⊆ A,
      (B.card : ℝ) ≤ C * (δ ^ 5)⁻¹ * Real.sqrt A.card ∧ Covers A B δ

theorem uniform_implies_fixed : UniformBound → FixedThreshold := by
  rintro ⟨C, hC, h⟩ δ hd h1
  exact ⟨_, mul_pos hC (inv_pos.mpr (pow_pos hd 5)), h δ hd h1⟩

end PSCC
