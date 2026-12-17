import PSCCLocalization

namespace PSCC
open Finset
open scoped Pointwise

/-- Finite convolution is commutative. -/
theorem finiteCorrelation_comm {G : Type*} [Fintype G] [AddCommGroup G]
    (f g : G → ℝ) (s : G) : finiteCorrelation f g s = finiteCorrelation g f s := by
  let e : G ≃ G := ⟨fun x => s-x, fun x => s-x, by intro x; simp [sub_sub_eq_add_sub,add_sub_cancel_left], by intro x; simp [sub_sub_eq_add_sub,add_sub_cancel_left]⟩
  have he (x : G) : s-(s-x)=x := by simp [sub_sub_eq_add_sub,add_sub_cancel_left]
  simpa [finiteCorrelation,e,he,mul_comm] using
    (Equiv.sum_comp e (fun x => f x*g (s-x))).symm

theorem finiteCorrelation_cauchy {G : Type*} [Fintype G] [AddCommGroup G]
    (f g : G → ℝ) (s : G) :
    (finiteCorrelation f g s)^2 ≤ (∑ x,(f x)^2)*(∑ x,(g x)^2) := by
  let e : G ≃ G := ⟨fun x => s-x, fun x => s-x, by intro x; simp [sub_sub_eq_add_sub,add_sub_cancel_left], by intro x; simp [sub_sub_eq_add_sub,add_sub_cancel_left]⟩
  have he : (∑ x, (g (s-x))^2) = ∑ x, (g x)^2 :=
    Equiv.sum_comp e (fun x => (g x)^2)
  simpa only [finiteCorrelation,he] using
    (sum_mul_sq_le_sq_mul_sq (univ : Finset G) f (fun x => g (s-x)))

theorem finiteCorrelation_shift_left {G : Type*} [Fintype G] [AddCommGroup G]
    (f g : G → ℝ) (s y : G) :
    finiteCorrelation (fun x => f (x-y)) g s = finiteCorrelation f g (s-y) := by
  unfold finiteCorrelation
  have h (x : G) : (s-y)-(x-y)=s-x := by abel
  have H := Equiv.sum_comp (Equiv.addRight (-y)) (fun x => f x*g ((s-y)-x))
  change (∑ x, f (x + -y)*g ((s-y)-(x + -y))) = _ at H
  simpa only [← sub_eq_add_neg,h] using H

theorem finiteCorrelation_sub_left {G : Type*} [Fintype G] [AddCommGroup G]
    (f g u : G → ℝ) (s : G) :
    finiteCorrelation (fun x => f x-g x) u s =
      finiteCorrelation f u s - finiteCorrelation g u s := by
  simp [finiteCorrelation,sub_mul,sum_sub_distrib]

/-- §5 localization on the actual survivors of the two analytic tests. -/
theorem bohr_test_survivor_localization {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (A S Q B : Finset G) (hA : A.Nonempty) (hB : B.Nonempty)
    (sym : ∀ z ∈ B, -z ∈ B) (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1)
    (popular : ∀ s ∈ S, δ*A.card ≤ ((A.filter fun x => s-x ∈ A).card:ℝ))
    (stable : ∀ y ∈ Q, let D := B.image (fun z => z+y)
      (((B\D) ∪ (D\B)).card:ℝ) ≤ (δ/100)^2*B.card) :
    let n : ℝ := A.card
    let e := δ/100
    let τ := δ^2/64
    let u : G → ℝ := fun x => if x ∈ A then 1 else 0
    let f := bohrAverage B (bohrAverage B u)
    let w : G → ℝ := fun x => if x ∈ A ∧ f x < τ then 1 else 0
    let T := S.filter fun s => |finiteCorrelation (bohrReject B 1 u) w s| ≤ e*n ∧
                               |finiteCorrelation (bohrReject B 2 u) u s| ≤ e*n
    let C := A.filter fun x => τ ≤ f x
    (∀ s ∈ T, δ*n/2 ≤ ((C.filter fun x => s-x ∈ A).card:ℝ)) ∧
      ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ := by
  classical
  intro n e τ u f w T
  have n0 : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hA)
  have e0 : 0 ≤ e := by dsimp [e]; positivity
  have e1 : e ≤ 1 := by dsimp [e]; linarith
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  have ub (x : G) : 0 ≤ u x ∧ u x ≤ 1 := by unfold u; split <;> norm_num
  have U : (∑ x, (u x)^2) = n := by
    have H (x : G) : (u x)^2 = if x ∈ A then (1:ℝ) else 0 := by
      unfold u; split <;> norm_num
    simp_rw [H]; rw [sum_boole]; simp [n]
  have um : (∑ x, u x) = n := by unfold u; rw [sum_boole]; simp [n]
  have fp (x : G) : 0 ≤ f x := (bohrAverage_bounds B (bohrAverage B u) hB
    (bohrAverage_bounds B u hB ub) x).1
  have fm : (∑ x, f x) = n := by
    change (∑ x, bohrAverage B (bohrAverage B u) x) = n
    rw [bohrAverage_mass _ _ hB,bohrAverage_mass _ _ hB,um]
  have eps : e^2 ≤ τ/2 := by dsimp [e,τ]; nlinarith only [sq_nonneg δ]
  have loss : (∑ x,(bohrAverage B w x)^2) ≤ τ*n :=
    discarded_smoothed_indicator B A sym τ τ0.le
  have indCard (D : Finset G) (s : G) :
      finiteCorrelation (fun x => if x ∈ D then 1 else 0) u s =
        ((D.filter fun x => s-x ∈ A).card:ℝ) := by
    unfold finiteCorrelation u
    simp_rw [ite_mul,one_mul,zero_mul,← ite_and]
    rw [sum_boole]
    apply congrArg (fun U : Finset G => (U.card : ℝ))
    ext x; simp
  have ww : w = fun x => if x ∈ A.filter (fun x => f x < τ) then 1 else 0 := by
    funext x; simp [w]
  have test_shift (s y : G) (hy : y ∈ Q) :
      |finiteCorrelation f u (s-y) - finiteCorrelation f u s| ≤ e*n := by
    rw [← finiteCorrelation_shift_left f u s y,← finiteCorrelation_sub_left]
    have H := finiteCorrelation_cauchy (fun x => f (x-y)-f x) u s
    rw [U] at H
    have be : (∑ x, (f (x-y)-f x)^2) ≤ e^2*n := by
      have K := bohrAverage_shift_l2 B (bohrAverage B u) y (e^2) hB (stable y hy)
      have ep : e^2 ≤ e := by nlinarith only [mul_nonneg e0 (sub_nonneg.mpr e1)]
      exact K.trans (mul_le_mul (pow_le_pow_left₀ (sq_nonneg e) ep 2)
        ((bohrAverage_l2_contraction B u hB).trans_eq U)
        (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    exact abs_le_of_sq_le_sq (H.trans ((mul_le_mul_of_nonneg_right be n0.le).trans_eq
      (by ring))) (by positivity)
  have rep (s : G) : finiteCorrelation u u s = ((A.filter fun x => s-x ∈ A).card:ℝ) :=
    indCard A s
  apply finite_test_localization A T Q f n δ τ e n0 δ0 τ0 (by dsimp [e]; linarith)
    fp fm rfl
  · intro x y hy
    exact (bohrAverage_shift_bound B (bohrAverage B u) x y (e^2) hB
      (fun z => bohrAverage_bounds B u hB ub z) (stable y hy)).trans eps
  · exact test_shift
  · intro s hs
    exact popular s (mem_filter.mp hs).1
  · intro s hs
    have H := (mem_filter.mp hs).2.1
    have t1 : |finiteCorrelation w u s - finiteCorrelation (bohrAverage B w) u s| ≤ e*n := by
      have eq : finiteCorrelation (bohrReject B 1 u) w s =
          finiteCorrelation w u s - finiteCorrelation (bohrAverage B w) u s := by
        have HP : finiteCorrelation (bohrAverage B u) w s =
            finiteCorrelation (bohrAverage B w) u s := by
          calc
            _ = finiteCorrelation w (bohrAverage B u) s := finiteCorrelation_comm _ _ _
            _ = graphDot w (bohrAverage B (fun x => u (s-x))) := by
              simp only [graphDot,finiteCorrelation,bohrAverage_reflect B u s _ sym]
            _ = graphDot (bohrAverage B w) (fun x => u (s-x)) := by
              simpa [graphDot,mul_comm] using (bohrAverage_selfAdjoint B (fun x => u (s-x)) w sym)
            _ = _ := rfl
        change finiteCorrelation (fun x => u x-bohrAverage B u x) w s = _
        rw [finiteCorrelation_sub_left,HP,finiteCorrelation_comm u w]
      simpa only [← eq] using H
    have t2sq := finiteCorrelation_cauchy (bohrAverage B w) u s
    rw [U] at t2sq
    have t2 : |finiteCorrelation (bohrAverage B w) u s| ≤ δ/8*n := by
      exact abs_le_of_sq_le_sq (t2sq.trans ((mul_le_mul_of_nonneg_right loss n0.le).trans_eq
        (by dsimp [τ]; ring))) (by positivity)
    have hcard : finiteCorrelation w u s =
        (((A.filter fun x => f x < τ).filter fun x => s-x ∈ A).card:ℝ) := by
      rw [ww]; exact indCard _ _
    have c := mul_le_mul_of_nonneg_right (show e+δ/8 ≤ δ/2 by dsimp [e]; linarith) n0.le
    linarith only [(abs_le.mp t1).2,(abs_le.mp t2).2,hcard,c]
  · intro s hs
    have H := (mem_filter.mp hs).2.2
    have hp := popular s (mem_filter.mp hs).1
    have h : finiteCorrelation (bohrReject B 2 u) u s =
        finiteCorrelation u u s - finiteCorrelation f u s := finiteCorrelation_sub_left u f u s
    rw [h,rep] at H
    linarith only [hp,(abs_le.mp H).2]

end PSCC
