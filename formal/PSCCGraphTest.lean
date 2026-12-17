import PSCCSpectral

namespace PSCC
open Finset

def graphDot {X : Type*} [Fintype X] (a b : X → ℝ) : ℝ :=
  ∑ x, a x * b x

/-- Pairwise Gram bounds imply the squared norm estimate for any signed sum. -/
theorem graph_signed_sum_bound {I X : Type*} [Fintype X]
    (S : Finset I) (v : I → X → ℝ) (s : I → ℝ) (n k : ℝ)
    (hn : 0 ≤ n) (hk : 0 ≤ k)
    (sign : ∀ i ∈ S, |s i| = 1)
    (diag : ∀ i ∈ S, graphDot (v i) (v i) ≤ n)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |graphDot (v i) (v j)| ≤ n*k) :
    (∑ x : X, (∑ i ∈ S, s i * v i x)^2) ≤
      n*((S.card : ℝ) + k*(S.card : ℝ)^2) := by
  classical
  have he : (∑ x : X, (∑ i ∈ S, s i * v i x)^2) =
      ∑ i ∈ S, ∑ j ∈ S, (s i * s j)*graphDot (v i) (v j) := by
    simp_rw [pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold graphDot
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  have hb (i : I) (hi : i ∈ S) :
      (∑ j ∈ S, (s i*s j)*graphDot (v i) (v j)) ≤ n + n*k*S.card := by
    have hh (j : I) (hj : j ∈ S) :
        (s i*s j)*graphDot (v i) (v j) ≤ (if j = i then n else 0) + n*k := by
      have ha : |(s i*s j)*graphDot (v i) (v j)| = |graphDot (v i) (v j)| := by
        rw [abs_mul, abs_mul, sign i hi, sign j hj, one_mul, one_mul]
      refine (le_abs_self _).trans ?_
      rw [ha]
      by_cases h : j = i
      · subst j
        have hpos : 0 ≤ graphDot (v i) (v i) := by
          unfold graphDot
          exact sum_nonneg fun x _ => mul_self_nonneg _
        rw [abs_of_nonneg hpos, if_pos rfl]
        exact (diag i hi).trans (le_add_of_nonneg_right (mul_nonneg hn hk))
      · rw [if_neg h, zero_add]
        exact off i hi j hj (Ne.symm h)
    have hsum := sum_le_sum hh
    rw [sum_add_distrib, sum_ite_eq', if_pos hi, sum_const, nsmul_eq_mul] at hsum
    linarith only [hsum]
  rw [he]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- Reflection correlations are exactly translation correlations. -/
theorem graph_reflected_corr {G : Type*} [AddCommGroup G] [Fintype G]
    (r : G → ℝ) (i j : G) :
    graphDot (fun x => r (i-x)) (fun x => r (j-x)) =
      graphDot r (fun x => r (x-(i-j))) := by
  unfold graphDot
  let e : G ≃ G :=
    { toFun := fun x => i-x
      invFun := fun x => i-x
      left_inv := fun x => sub_sub_cancel i x
      right_inv := fun x => sub_sub_cancel i x }
  apply Fintype.sum_equiv e
  intro x
  change r (i-x) * r (j-x) = r (i-x) * r ((i-x)-(i-j))
  have h : j-x = (i-x)-(i-j) := by abel
  rw [← h]

end PSCC


namespace PSCC
open Finset

/-- Finite real Cauchy–Schwarz for the counting inner product. -/
theorem graph_dot_sq_le {X : Type*} [Fintype X] (a b : X → ℝ) :
    graphDot a b ^ 2 ≤ graphDot a a * graphDot b b := by
  classical
  let A := graphDot a a
  let B := graphDot b b
  let C := graphDot a b
  have Ad : (∑ x, a x ^ 2) = A := by simp [A, graphDot, pow_two]
  have Bd : (∑ x, b x ^ 2) = B := by simp [B, graphDot, pow_two]
  have hA : 0 ≤ A := by
    rw [← Ad]
    exact sum_nonneg fun x _ => sq_nonneg (a x)
  change C^2 ≤ A*B
  rcases hA.eq_or_lt with hz | hp
  · have az (x : X) : a x = 0 := by
      have hh : a x ^ 2 ≤ ∑ y, a y ^ 2 :=
        single_le_sum (f := fun y => a y^2) (fun y _ => sq_nonneg _) (mem_univ x)
      rw [Ad, ← hz] at hh
      nlinarith
    simp [C, graphDot, az, ← hz]
  · have hq : (∑ x, (A*b x-C*a x)^2) = A*(A*B-C^2) := by
      have eq (x : X) :
          (A*b x-C*a x)^2 = A^2*b x^2 - (2*A*C)*(a x*b x) + C^2*a x^2 := by ring
      simp_rw [eq]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, Ad, Bd]
      change A^2*B - (2*A*C)*C + C^2*A = _
      ring
    have hh : 0 ≤ ∑ x, (A*b x-C*a x)^2 := sum_nonneg fun x _ => sq_nonneg _
    rw [hq] at hh
    linarith [(mul_nonneg_iff_of_pos_left hp).mp hh]

end PSCC


namespace PSCC
open Finset

/-- Exceptional sets satisfying the Gram separation have bounded size. -/
theorem graph_exceptional_independent_bound {I X : Type*} [Fintype X]
    (S : Finset I) (hS : S.Nonempty) (v : I → X → ℝ) (w : X → ℝ) (n e k : ℝ)
    (hn : 0 < n) (he : 0 ≤ e) (hk : 0 ≤ k) (hgap : 0 < e^2/16-k)
    (diag : ∀ i ∈ S, graphDot (v i) (v i) ≤ n)
    (off : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → |graphDot (v i) (v j)| ≤ n*k)
    (hw : graphDot w w ≤ 4*n)
    (hex : ∀ i ∈ S, e*n/2 ≤ |graphDot w (v i)|) :
    (S.card : ℝ) ≤ (e^2/16-k)⁻¹ := by
  let s (i : I) : ℝ := if 0 ≤ graphDot w (v i) then 1 else -1
  let z (x : X) := ∑ i ∈ S, s i * v i x
  have hs (i : I) (_ : i ∈ S) : |s i| = 1 := by unfold s; split <;> norm_num
  have ha (i : I) : s i * graphDot w (v i) = |graphDot w (v i)| := by
    unfold s
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have heq : graphDot w z = ∑ i ∈ S, s i * graphDot w (v i) := by
    unfold graphDot z
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro x _
    ring
  have hmass := sum_le_sum hex
  rw [sum_const, nsmul_eq_mul] at hmass
  have hl : (S.card : ℝ)*e*n/2 ≤ graphDot w z := by
    rw [heq]
    simp_rw [ha]
    convert hmass using 1; ring
  have hz : graphDot z z ≤ n*((S.card : ℝ) + k*(S.card : ℝ)^2) := by
    simpa [graphDot, z, pow_two] using graph_signed_sum_bound S v s n k hn.le hk hs diag off
  have hz0 : 0 ≤ graphDot z z := sum_nonneg fun x _ => mul_self_nonneg _
  have hrp : 0 ≤ (S.card : ℝ) + k*(S.card : ℝ)^2 := by positivity
  have hsq := graph_dot_sq_le w z
  have h := hsq.trans (mul_le_mul hw hz hz0 (by positivity))
  have r : 0 ≤ graphDot w z := (by positivity : 0 ≤ (S.card : ℝ)*e*n/2).trans hl
  have rhs : 0 ≤ 2*n*Real.sqrt ((S.card : ℝ)+k*(S.card : ℝ)^2) := by positivity
  have htop : graphDot w z ≤ 2*n*Real.sqrt ((S.card : ℝ)+k*(S.card : ℝ)^2) := by
    apply (sq_le_sq₀ r rhs).mp
    rw [mul_pow, Real.sq_sqrt hrp]
    nlinarith only [h]
  exact spectral_independent_bound _ n e k (by exact_mod_cast card_pos.mpr hS)
    hn he hk hgap (hl.trans htop)

end PSCC

