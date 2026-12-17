import PSCCLocalTrial

namespace PSCC
open Finset

/-- Average a family of conditional placement laws over the finite top
    pattern draw. A zero-weight pattern needs no placement construction. -/
theorem placement_law_mix {Γ Ω : Type*} [Fintype Γ] [Fintype Ω] (Z : Finset ℤ)
    (w : Γ → ℝ) (hw : ∀ z, 0 ≤ w z) (unit : ∑ z, w z = 1)
    (size : Ω → ℝ) (miss : ℤ → Ω → ℝ) (K : ℝ) (ε : ℤ → Γ → ℝ)
    (laws : ∀ z, 0 < w z → ∃ p : Ω → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
      fExp univ p size ≤ K ∧ ∀ s ∈ Z, fExp univ p (miss s) ≤ ε s z) :
    ∃ p : Ω → ℝ, (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
      fExp univ p size ≤ K ∧ ∀ s ∈ Z,
        fExp univ p (miss s) ≤ fExp univ w (ε s) := by
  classical
  have one (z : Γ) : ∃ p : Ω → ℝ, (∀ x, 0 ≤ p x) ∧
      (0 < w z → (∑ x, p x) = 1 ∧ fExp univ p size ≤ K ∧
        ∀ s ∈ Z, fExp univ p (miss s) ≤ ε s z) := by
    by_cases h : 0 < w z
    · obtain ⟨p,hp,u,c,m⟩ := laws z h
      exact ⟨p,hp,fun _ => ⟨u,c,m⟩⟩
    · exact ⟨fun _ => 0,fun _ => le_rfl,fun hz => (h hz).elim⟩
  choose p hp cond using one
  let mix (x : Ω) := ∑ z, w z*p z x
  have ex (f : Ω → ℝ) : fExp univ mix f =
      fExp univ w (fun z => fExp univ (p z) f) := by
    unfold fExp mix
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_assoc _ _ _
  have un : ∑ x, mix x = 1 := by
    rw [show (∑ x, mix x) = fExp univ mix (fun _ => 1) by simp [fExp],ex]
    unfold fExp
    simp only [mul_one]
    rw [← unit]
    apply sum_congr rfl
    intro z _
    by_cases h : 0 < w z
    · rw [(cond z h).1,mul_one]
    · have eq : w z=0 := le_antisymm (le_of_not_gt h) (hw z)
      simp [eq]
  refine ⟨mix,fun _ => sum_nonneg (fun z _ => mul_nonneg (hw z) (hp z _)),un,?_,?_⟩
  · rw [ex]
    unfold fExp
    have H := sum_le_sum (g:=fun z => w z*K) (s:=(univ : Finset Γ)) (fun z _ => by
      by_cases h : 0 < w z
      · exact mul_le_mul_of_nonneg_left (cond z h).2.1 (hw z)
      · have eq : w z=0 := le_antisymm (le_of_not_gt h) (hw z)
        simp [eq])
    rwa [← sum_mul,unit,one_mul] at H
  · intro s hs
    rw [ex]
    exact sum_le_sum fun z _ => by
      by_cases h : 0 < w z
      · exact mul_le_mul_of_nonneg_left ((cond z h).2.2 s hs) (hw z)
      · have eq : w z=0 := le_antisymm (le_of_not_gt h) (hw z)
        simp [eq]

end PSCC
