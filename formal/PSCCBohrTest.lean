import PSCCBohrAverage
import PSCCGraphTest

namespace PSCC
open Finset

section
variable {G : Type*} [Fintype G] [AddCommGroup G]

noncomputable def bohrPower (B : Finset G) : ℕ → (G → ℝ) → G → ℝ
  | 0, f => f
  | p+1, f => bohrAverage B (bohrPower B p f)

noncomputable def bohrReject (B : Finset G) (p : ℕ) (f : G → ℝ) (x : G) : ℝ :=
  f x - bohrPower B p f x

omit [Fintype G] in
theorem bohrAverage_add_input (B : Finset G) (f g : G → ℝ) (x : G) :
    bohrAverage B (f+g) x = bohrAverage B f x+bohrAverage B g x := by
  simp [bohrAverage,Pi.add_apply,sum_add_distrib,add_div]

omit [Fintype G] in
theorem bohrPower_add_input (B : Finset G) (p : ℕ) (f g : G → ℝ) :
    bohrPower B p (f+g) = bohrPower B p f+bohrPower B p g := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext x
    simp only [bohrPower,ih,Pi.add_apply]
    exact bohrAverage_add_input B _ _ _

omit [Fintype G] in
theorem bohrPower_reflect (B : Finset G) (p : ℕ) (f : G → ℝ) (s : G)
    (sym : ∀ z ∈ B, -z ∈ B) :
    bohrPower B p (fun x => f (s-x)) = fun x => bohrPower B p f (s-x) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    funext x
    simp only [bohrPower,ih]
    exact bohrAverage_reflect B _ _ _ sym

theorem bohrPower_selfAdjoint (B : Finset G) (p : ℕ)
    (f g : G → ℝ) (sym : ∀ z ∈ B, -z ∈ B) :
    graphDot g (bohrPower B p f) = graphDot (bohrPower B p g) f := by
  have commute (g : G → ℝ) : ∀ n, bohrPower B n (bohrAverage B g) =
      bohrAverage B (bohrPower B n g) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [bohrPower,ih]
  induction p generalizing g with
  | zero => rfl
  | succ p ih =>
    calc
      _ = graphDot (bohrAverage B g) (bohrPower B p f) :=
        bohrAverage_selfAdjoint B (bohrPower B p f) g sym
      _ = graphDot (bohrPower B p (bohrAverage B g)) f := ih _
      _ = _ := by rw [commute]; rfl

theorem bohrPower_norm_le (B : Finset G) (hB : B.Nonempty) (p : ℕ) (w : G → ℝ) :
    (∑ x,(bohrPower B p w x)^2) ≤ ∑ x,(w x)^2 := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => exact (bohrAverage_l2_contraction B (bohrPower B p w) hB).trans ih

theorem bohrReject_norm_le (B : Finset G) (hB : B.Nonempty) (p : ℕ) (w : G → ℝ) :
    graphDot (bohrReject B p w) (bohrReject B p w) ≤ 4*graphDot w w := by
  simp_rw [graphDot,← pow_two,bohrReject]
  calc
    _ ≤ ∑ x, (2*(w x)^2+2*(bohrPower B p w x)^2) := by
      exact sum_le_sum fun x _ => by nlinarith only [sq_nonneg (w x+bohrPower B p w x)]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [bohrPower_norm_le B hB p w]

omit [Fintype G] in
theorem bohrReject_add_input (B : Finset G) (p : ℕ) (f r : G → ℝ) :
    bohrReject B p (f+r) = bohrReject B p f+bohrReject B p r := by
  funext x
  simp only [bohrReject,bohrPower_add_input,Pi.add_apply]
  ring

theorem bohrReject_dot_add (B : Finset G) (p : ℕ) (f r w : G → ℝ) (s : G)
    (sym : ∀ z ∈ B, -z ∈ B) :
    graphDot w (fun x => bohrReject B p (f+r) (s-x)) =
      graphDot w (fun x => bohrReject B p f (s-x)) +
        graphDot (bohrReject B p w) (fun x => r (s-x)) := by
  rw [bohrReject_add_input]
  have dotAdd : graphDot w (fun x => (bohrReject B p f + bohrReject B p r) (s-x)) =
      graphDot w (fun x => bohrReject B p f (s-x)) +
        graphDot w (fun x => bohrReject B p r (s-x)) := by
    simp [graphDot,Pi.add_apply,mul_add,sum_add_distrib]
  rw [dotAdd]
  congr 1
  have adj := bohrPower_selfAdjoint B p (fun x => r (s-x)) w sym
  rw [bohrPower_reflect B p r s sym] at adj
  simp only [graphDot,bohrReject,mul_sub,sub_mul,sum_sub_distrib] at *
  rw [adj]

/-- Every independent family from either smoothing test has bounded size.
    The actual rejection operator is used, not an arbitrary test norm. -/
theorem bohr_test_independence (B S E : Finset G) (hB : B.Nonempty) (hS : S.Nonempty)
    (p : ℕ) (f r w : G → ℝ) (n e k : ℝ) (hn : 0 < n) (he : 0 ≤ e)
    (hk : 0 ≤ k) (gap : 0 < e^2/16-k)
    (sym : ∀ z ∈ B, -z ∈ B)
    (wNorm : graphDot w w ≤ n) (rNorm : graphDot r r ≤ n)
    (off : ∀ d ∉ E, |graphDot r (fun x => r (x-d))| ≤ n*k)
    (indep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s-t ∉ E)
    (smooth : ∀ s ∈ S, |graphDot w (fun x => bohrReject B p f (s-x))| ≤ e*n/2)
    (exceptional : ∀ s ∈ S,
      e*n < |graphDot w (fun x => bohrReject B p (f+r) (s-x))|) :
    (S.card:ℝ) ≤ (e^2/16-k)⁻¹ := by
  apply graph_exceptional_independent_bound S hS (fun s x => r (s-x))
    (bohrReject B p w) n e k hn he hk gap
  · intro s _
    rw [graph_reflected_corr,sub_self]
    simpa using rNorm
  · intro s hs t ht ne
    rw [graph_reflected_corr]
    exact off _ (indep s hs t ht ne)
  · exact (bohrReject_norm_le B hB p w).trans (mul_le_mul_of_nonneg_left wNorm (by norm_num))
  · intro s hs
    have H := exceptional s hs
    rw [bohrReject_dot_add B p f r w s sym] at H
    have H' := H.trans_le (abs_add_le _ _)
    linarith only [H',smooth s hs]

end

end PSCC
namespace PSCC
open Finset

section
variable {G : Type*} [Fintype G] [AddCommGroup G]

/-- Reflection preserves the squared counting norm. -/
theorem graphDot_reflect_energy (w : G → ℝ) (s : G) :
    graphDot (fun x => w (s-x)) (fun x => w (s-x)) = graphDot w w := by
  simpa only [sub_self,sub_zero] using graph_reflected_corr w s s

theorem smooth_test_from_norm (w f : G → ℝ) (s : G) (n e : ℝ)
    (n0 : 0 ≤ n) (e0 : 0 ≤ e)
    (hw : graphDot w w ≤ n) (hf : graphDot f f ≤ (e/2)^2*n) :
    |graphDot w (fun x => f (s-x))| ≤ e*n/2 := by
  have hh := graph_dot_sq_le w (fun x => f (s-x))
  rw [graphDot_reflect_energy f s] at hh
  have f0 : 0 ≤ graphDot f f := sum_nonneg fun _ _ => mul_self_nonneg _
  have bound := hh.trans (mul_le_mul hw hf f0 n0)
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs]
  exact bound.trans_eq (by ring)

end

end PSCC
