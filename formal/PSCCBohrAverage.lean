import PSCC
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
open scoped Pointwise
namespace PSCC
open Finset

/-- Finite convolution with the uniform distribution on B. -/
noncomputable def bohrAverage {G : Type*} [AddGroup G]
    (B : Finset G) (f : G → ℝ) (x : G) : ℝ :=
  (∑ z ∈ B, f (x-z))/(B.card:ℝ)

theorem bohrAverage_bounds {G : Type*} [AddGroup G]
    (B : Finset G) (f : G → ℝ) (hB : B.Nonempty)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : G) :
    0 ≤ bohrAverage B f x ∧ bohrAverage B f x ≤ 1 := by
  have p : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  unfold bohrAverage
  refine ⟨div_nonneg (sum_nonneg fun z _ => (hf (x-z)).1) p.le,?_⟩
  apply (div_le_iff₀ p).mpr
  calc
    _ ≤ ∑ _z ∈ B, (1:ℝ) := sum_le_sum fun z _ => (hf (x-z)).2
    _ = _ := by simp

/-- Translating the argument of a convolution translates exactly the
    averaging set. -/
theorem bohrAverage_shift {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (f : G → ℝ) (x y : G) :
    bohrAverage B f (x-y) = bohrAverage (B.image (fun z => z+y)) f x := by
  have inj : Function.Injective (fun z : G => z+y) := fun _ _ h => add_right_cancel h
  unfold bohrAverage
  rw [card_image_of_injective B inj, sum_image (fun _ _ _ _ h => inj h)]
  congr 1
  apply sum_congr rfl
  intro z _
  congr 1
  abel

/-- Pointwise stability of averaging from a symmetric-difference bound. -/
theorem bohrAverage_shift_bound {G : Type*} [AddCommGroup G] [DecidableEq G]
    (B : Finset G) (f : G → ℝ) (x y : G) (ε : ℝ) (hB : B.Nonempty)
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (budget : let C := B.image (fun z => z+y)
      ((((B\C) ∪ (C\B)).card:ℕ):ℝ) ≤ ε*B.card) :
    |bohrAverage B f (x-y) - bohrAverage B f x| ≤ ε := by
  classical
  let C := B.image (fun z => z+y)
  let g := fun z => f (x-z)
  have hc : C.card = B.card :=
    card_image_of_injective B (fun _ _ h => add_right_cancel h)
  have p : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  have CB : (∑ z ∈ C\B,g z) + (∑ z ∈ C∩B,g z) = ∑ z ∈ C,g z := by
    rw [← sum_union (disjoint_sdiff_inter _ _)]
    congr 1
    ext z
    by_cases h : z ∈ B <;> simp [h]
  have BC : (∑ z ∈ B\C,g z) + (∑ z ∈ B∩C,g z) = ∑ z ∈ B,g z := by
    rw [← sum_union (disjoint_sdiff_inter _ _)]
    congr 1
    ext z
    by_cases h : z ∈ C <;> simp [h]
  rw [inter_comm C B] at CB
  have measure (S : Finset G) : 0 ≤ ∑ z ∈ S,g z ∧ (∑ z ∈ S,g z) ≤ S.card := by
    refine ⟨sum_nonneg (fun z _ => (hf (x-z)).1), ?_⟩
    exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun z _ => (hf (x-z)).2)).trans_eq (by simp)
  have Cb := measure (C\B)
  have Bb := measure (B\C)
  have disj : Disjoint (B\C) (C\B) := by
    rw [disjoint_left]
    intro z h1 h2
    exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
  change (((B\C) ∪ (C\B)).card:ℝ) ≤ ε*B.card at budget
  rw [card_union_of_disjoint disj, Nat.cast_add] at budget
  have diff : |(∑ z ∈ C,g z) - ∑ z ∈ B,g z| ≤ ε*B.card := by
    apply abs_le.mpr
    constructor <;> linarith only [CB,BC,Cb.1,Cb.2,Bb.1,Bb.2,budget]
  rw [bohrAverage_shift]
  change |(∑ z ∈ C,g z)/(C.card:ℝ) - (∑ z ∈ B,g z)/(B.card:ℝ)| ≤ ε
  rw [hc,← sub_div,abs_div,abs_of_pos p]
  exact (div_le_iff₀ p).mpr diff

end PSCC
namespace PSCC
open Finset

/-- Count a level set of a nonnegative function by its exact mass. -/
theorem finite_level_card_le {G : Type*} [Fintype G] (S : Finset G)
    (f : G → ℝ) (t M : ℝ) (ht : 0 < t)
    (nonneg : ∀ x, 0 ≤ f x) (large : ∀ x ∈ S, t ≤ f x)
    (mass : ∑ x, f x ≤ M) :
    (S.card:ℝ) ≤ M/t := by
  apply (le_div_iff₀ ht).mpr
  calc
    _ = ∑ _x ∈ S, t := by simp
    _ ≤ ∑ x ∈ S, f x := sum_le_sum large
    _ ≤ ∑ x, f x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => nonneg x)
    _ ≤ _ := mass

/-- Difference neighbourhood of a positive level set under controlled
    translations. -/
theorem smoothed_difference_card {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (C Q : Finset G) (f : G → ℝ) (τ err M : ℝ)
    (hτ : err < τ) (nonneg : ∀ x, 0 ≤ f x) (mass : ∑ x, f x ≤ M)
    (large : ∀ x ∈ C, τ ≤ f x)
    (stable : ∀ x : G, ∀ y ∈ Q, |f (x-y)-f x| ≤ err) :
    ((C-Q).card:ℝ) ≤ M/(τ-err) := by
  apply finite_level_card_le _ f (τ-err) M (sub_pos.mpr hτ) nonneg _ mass
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
  have hh := (abs_le.mp (stable x y hy)).1
  linarith only [hh,large x hx]

def finiteCorrelation {G : Type*} [Fintype G] [AddCommGroup G]
    (f u : G → ℝ) (s : G) : ℝ := ∑ x, f x*u (s-x)

theorem finiteCorrelation_mass {G : Type*} [Fintype G] [AddCommGroup G]
    (f u : G → ℝ) : (∑ s, finiteCorrelation f u s) = (∑ x, f x)*(∑ x, u x) := by
  classical
  unfold finiteCorrelation
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum]
  congr 1
  simpa only [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-x)) u

/-- Difference neighbourhood of target sums in the second test. -/
theorem target_correlation_card {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (S Q : Finset G) (f u : G → ℝ)
    (n δ e : ℝ) (hn : 0 < n) (hδ : e < δ)
    (fn : ∀ x, 0 ≤ f x) (un : ∀ x, 0 ≤ u x)
    (fmass : ∑ x, f x = n) (umass : ∑ x, u x = n)
    (large : ∀ s ∈ S, δ*n ≤ finiteCorrelation f u s)
    (stable : ∀ s : G, ∀ y ∈ Q,
      |finiteCorrelation f u (s-y)-finiteCorrelation f u s| ≤ e*n) :
    ((S-Q).card:ℝ) ≤ n/(δ-e) := by
  have mass : (∑ s, finiteCorrelation f u s) ≤ n*n := by
    rw [finiteCorrelation_mass,fmass,umass]
  have h := finite_level_card_le (S-Q) (finiteCorrelation f u)
    ((δ-e)*n) (n*n) (mul_pos (sub_pos.mpr hδ) hn)
    (fun s => sum_nonneg fun x _ => mul_nonneg (fn x) (un (s-x))) (by
      intro z hz
      obtain ⟨s,hs,y,hy,rfl⟩ := Finset.mem_sub.mp hz
      have hh := (abs_le.mp (stable s y hy)).1
      linarith only [hh,large s hs]) mass
  exact h.trans_eq (by field_simp [hn.ne',sub_ne_zero.mpr hδ.ne']; ring)

end PSCC
namespace PSCC
open Finset

/-- Symmetric averaging sets commute with all reflections. -/
theorem bohrAverage_reflect {G : Type*} [AddCommGroup G]
    (B : Finset G) (f : G → ℝ) (s x : G) (sym : ∀ z ∈ B, -z ∈ B) :
    bohrAverage B (fun z => f (s-z)) x = bohrAverage B f (s-x) := by
  classical
  unfold bohrAverage
  congr 1
  refine sum_bij (fun z _ => -z) (fun z hz => sym z hz) ?_ ?_ ?_
  · intro a _ b _ eq
    exact neg_injective eq
  · intro b hb
    exact ⟨-b,sym b hb,neg_neg b⟩
  · intro z _
    exact congrArg f (by abel : s-(x-z) = s-x-(-z))

/-- Counting inner product: the averaging operator is self-adjoint on
    a symmetric averaging set. -/
theorem bohrAverage_selfAdjoint {G : Type*} [Fintype G] [AddCommGroup G]
    (B : Finset G) (f g : G → ℝ) (sym : ∀ z ∈ B, -z ∈ B) :
    (∑ x, g x*bohrAverage B f x) = ∑ x, bohrAverage B g x*f x := by
  classical
  unfold bohrAverage
  have left : (∑ x : G, g x*((∑ z ∈ B, f (x-z))/(B.card:ℝ))) =
      (∑ z ∈ B, ∑ x : G, g x*f (x-z))/(B.card:ℝ) := by
    simp_rw [← mul_div_assoc, mul_sum, div_eq_mul_inv]
    rw [← sum_mul, sum_comm]
  have right : (∑ x : G, ((∑ z ∈ B, g (x-z))/(B.card:ℝ))*f x) =
      (∑ z ∈ B, ∑ x : G, g (x-z)*f x)/(B.card:ℝ) := by
    simp_rw [div_mul_eq_mul_div, sum_mul, div_eq_mul_inv]
    rw [← sum_mul, sum_comm]
  rw [left,right]
  congr 1
  apply sum_bij (fun z _ => -z) (fun z hz => sym z hz)
  · intro a _ b _ eq
    exact neg_injective eq
  · intro b hb
    exact ⟨-b,sym b hb,neg_neg b⟩
  · intro z _
    have h := Equiv.sum_comp (Equiv.addRight z) (fun x : G => g x*f (x-z))
    symm
    simpa [sub_neg_eq_add, add_sub_cancel_right] using h

/-- Averaging preserves total mass when the kernel is nonempty. -/
theorem bohrAverage_mass {G : Type*} [Fintype G] [AddCommGroup G]
    (B : Finset G) (f : G → ℝ) (hB : B.Nonempty) :
    (∑ x, bohrAverage B f x) = ∑ x, f x := by
  classical
  have Bp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  unfold bohrAverage
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  have h (z : G) : (∑ x, f (x-z)) = ∑ x, f x :=
    by simpa only [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-z)) f
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul]
  field_simp

/-- Counting L² contraction of averaging. -/
theorem bohrAverage_l2_contraction {G : Type*} [Fintype G] [AddCommGroup G]
    (B : Finset G) (f : G → ℝ) (hB : B.Nonempty) :
    (∑ x, (bohrAverage B f x)^2) ≤ ∑ x, (f x)^2 := by
  classical
  have Bp : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  have P (x : G) : (bohrAverage B f x)^2 ≤ bohrAverage B (fun z => (f z)^2) x := by
    have H : (∑ z ∈ B, f (x-z))^2 ≤ (B.card:ℝ)*(∑ z ∈ B, (f (x-z))^2) := by
      simpa using sum_mul_sq_le_sq_mul_sq B (fun _ => (1:ℝ)) (fun z => f (x-z))
    unfold bohrAverage
    rw [div_pow]
    apply (div_le_iff₀ (pow_pos Bp 2)).mpr
    convert H using 1
    field_simp
    ring
  exact (sum_le_sum fun x _ => P x).trans_eq (bohrAverage_mass B (fun z => (f z)^2) hB)

end PSCC
namespace PSCC
open Finset

theorem bohrAverage_monotone {G : Type*} [AddGroup G]
    (B : Finset G) {f g : G → ℝ} (h : ∀ x, f x ≤ g x) (x : G) :
    bohrAverage B f x ≤ bohrAverage B g x := by
  unfold bohrAverage
  exact div_le_div_of_nonneg_right (sum_le_sum fun z _ => h (x-z)) (Nat.cast_nonneg _)

/-- Low-density points have small smoothed indicator norm. This is the
    estimate used for the first of the two localization tests. -/
theorem discarded_smoothed_indicator {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]
    (B A : Finset G) (sym : ∀ z ∈ B, -z ∈ B) (τ : ℝ) (τ0 : 0 ≤ τ) :
    let u (x : G) : ℝ := if x ∈ A then 1 else 0
    let h₀ := bohrAverage B (bohrAverage B u)
    let w (x : G) : ℝ := if x ∈ A ∧ h₀ x < τ then 1 else 0
    (∑ x, (bohrAverage B w x)^2) ≤ τ*A.card := by
  classical
  intro u h₀ w
  have wu (x : G) : w x ≤ u x := by
    by_cases h : x ∈ A <;> by_cases ht : h₀ x < τ <;> simp [u,w,h,ht]
  have w0 (x : G) : 0 ≤ w x := by
    by_cases h : x ∈ A ∧ h₀ x < τ <;> simp [w,h]
  have hP (x : G) : bohrAverage B (bohrAverage B w) x ≤ h₀ x :=
    bohrAverage_monotone B (bohrAverage_monotone B wu) x
  have eq := bohrAverage_selfAdjoint B w (bohrAverage B w) sym
  simp_rw [← pow_two] at eq
  rw [eq]
  calc
    _ ≤ ∑ x, w x*h₀ x := by
      exact sum_le_sum fun x _ => by
        simpa [mul_comm] using mul_le_mul_of_nonneg_left (hP x) (w0 x)
    _ ≤ ∑ x, (if x ∈ A then τ else 0) := by
      apply sum_le_sum
      intro x _
      by_cases h : x ∈ A
      · by_cases ht : h₀ x < τ
        · simpa [w,h,ht] using ht.le
        · simp [w,h,ht,τ0]
      · simp [w,h]
    _ = _ := by
      rw [← sum_filter]
      simp [sum_const,nsmul_eq_mul,mul_comm]

end PSCC
namespace PSCC
open Finset

/-- The counting L² error of translating the average is bounded by the
    normalized symmetric-difference size. Applied to Pu, this is the
    L² smoothing estimate used by the target correlation test. -/
theorem bohrAverage_shift_l2 {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (B : Finset G) (f : G → ℝ) (y : G) (e : ℝ)
    (hB : B.Nonempty)
    (bound : let C := B.image (fun z => z+y)
      ((((B\C) ∪ (C\B)).card:ℕ):ℝ) ≤ e*(B.card:ℝ)) :
    (∑ x, (bohrAverage B f (x-y)-bohrAverage B f x)^2) ≤ e^2*∑ x, (f x)^2 := by
  classical
  let C := B.image (fun z => z+y)
  let U := (C\B) ∪ (B\C)
  have hc : C.card = B.card :=
    card_image_of_injective B (fun _ _ h => add_right_cancel h)
  have bp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  have ub : (U.card:ℝ) ≤ e*B.card := by
    simpa [U,C,union_comm] using bound
  let v (x z : G) := if z ∈ C\B then f (x-z) else -f (x-z)
  have decomp (x : G) :
      bohrAverage B f (x-y)-bohrAverage B f x = (∑ z ∈ U,v x z)/(B.card:ℝ) := by
    rw [bohrAverage_shift]
    change bohrAverage C f x - bohrAverage B f x = _
    unfold bohrAverage
    rw [hc,← sub_div]
    congr 1
    have d : Disjoint (C\B) (B\C) := by
      exact disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1
    unfold U
    rw [sum_union d]
    have a : (∑ z ∈ C\B,v x z) = ∑ z ∈ C\B,f (x-z) :=
      sum_congr rfl fun z hz => if_pos hz
    have b : (∑ z ∈ B\C,v x z) = -(∑ z ∈ B\C,f (x-z)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z hz => if_neg (disjoint_left.mp d · hz)
    rw [a,b]
    have l := sum_sdiff (s₁ := C∩B) (s₂ := C) (inter_subset_left : C∩B ⊆ C)
      (f := fun z => f (x-z))
    have r := sum_sdiff (s₁ := C∩B) (s₂ := B) (inter_subset_right : C∩B ⊆ B)
      (f := fun z => f (x-z))
    have el : C\(C∩B) = C\B := by
      ext z
      simp only [mem_sdiff,mem_inter]
      tauto
    have er : B\(C∩B) = B\C := by
      ext z
      simp only [mem_sdiff,mem_inter]
      tauto
    rw [el] at l
    rw [er] at r
    linarith only [l,r]
  have sqV (x z : G) : (v x z)^2 = (f (x-z))^2 := by
    unfold v
    split <;> ring
  have point (x : G) :
      (bohrAverage B f (x-y)-bohrAverage B f x)^2 ≤
        (U.card:ℝ)/(B.card:ℝ)^2*(∑ z ∈ U,(f (x-z))^2) := by
    rw [decomp,div_pow]
    have cs : (∑ z ∈ U,v x z)^2 ≤ (U.card:ℝ)*(∑ z ∈ U,(f (x-z))^2) := by
      simpa [sqV] using sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (v x)
    exact (div_le_div_of_nonneg_right cs (sq_nonneg _)).trans_eq (by ring)
  have energy : (∑ x, ∑ z ∈ U,(f (x-z))^2) = (U.card:ℝ)*∑ x,(f x)^2 := by
    rw [sum_comm]
    have h (z : G) : (∑ x,(f (x-z))^2) = ∑ x,(f x)^2 := by
      simpa only [sub_eq_add_neg] using Equiv.sum_comp (Equiv.addRight (-z)) (fun x => (f x)^2)
    simp_rw [h,sum_const,nsmul_eq_mul]
  have r : 0 ≤ (U.card:ℝ)/(B.card:ℝ) := by positivity
  have rel : (U.card:ℝ)/(B.card:ℝ) ≤ e := (div_le_iff₀ bp).mpr ub
  calc
    _ ≤ ∑ x, ((U.card:ℝ)/(B.card:ℝ)^2)*(∑ z ∈ U,(f (x-z))^2) := sum_le_sum fun x _ => point x
    _ = ((U.card:ℝ)/(B.card:ℝ))^2*(∑ x,(f x)^2) := by
      rw [← mul_sum,energy]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r rel 2) (sum_nonneg fun _ _ => sq_nonneg _)

end PSCC
