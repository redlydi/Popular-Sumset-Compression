import PSCCBohrAverage
import PSCCBohrTest
import PSCCDiscreteFourier

namespace PSCC
open Finset
open scoped Pointwise

/-- Transfer the two analytic tests to the three finite localization
    conclusions. No rank or density assumption on the targets is used here. -/
theorem finite_test_localization {G : Type*} [Fintype G] [AddCommGroup G]
    [DecidableEq G] (A S Q : Finset G) (f : G → ℝ) (n δ τ e : ℝ)
    (n0 : 0 < n) (δ0 : 0 < δ) (τ0 : 0 < τ)
    (eSmall : 2*e ≤ δ/2)
    (fn : ∀ x, 0 ≤ f x) (massf : ∑ x, f x = n) (massA : (A.card:ℝ) = n)
    (shiftf : ∀ x, ∀ y ∈ Q, |f (x-y)-f x| ≤ τ/2)
    (shiftcorr : ∀ s, ∀ y ∈ Q, |finiteCorrelation f (fun x => if x ∈ A then 1 else 0) (s-y) -
      finiteCorrelation f (fun x => if x ∈ A then 1 else 0) s| ≤ e*n)
    (popular : ∀ s ∈ S, δ*n ≤ ((A.filter fun x => s-x ∈ A).card:ℝ))
    (test1 : ∀ s ∈ S, (((A.filter fun x => f x < τ).filter fun x => s-x ∈ A).card : ℝ) ≤ δ*n/2)
    (test2 : ∀ s ∈ S, (δ-e)*n ≤ finiteCorrelation f (fun x => if x ∈ A then 1 else 0) s) :
    let C := A.filter fun x => τ ≤ f x
    (∀ s ∈ S, δ*n/2 ≤ ((C.filter fun x => s-x ∈ A).card:ℝ)) ∧
      ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((S-Q).card:ℝ) ≤ 2*n/δ := by
  classical
  intro C
  let L := A.filter fun x => f x < τ
  let u := fun x => if x ∈ A then (1:ℝ) else 0
  have Cbig (x : G) (hx : x ∈ C) : τ ≤ f x := (mem_filter.mp hx).2
  have rep (s : G) : (A.filter fun x => s-x ∈ A) ⊆
      (C.filter fun x => s-x ∈ A) ∪ (L.filter fun x => s-x ∈ A) := by
    intro x hx
    obtain ⟨ha,hx⟩ := mem_filter.mp hx
    by_cases h : τ ≤ f x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,h⟩,hx⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ha,lt_of_not_ge h⟩,hx⟩)
  have mU : ∑ x, u x = n := by unfold u; rw [sum_boole]; simpa using massA
  have mC : (∑ s, finiteCorrelation f u s) ≤ n*n := by
    rw [finiteCorrelation_mass,massf,mU]
  refine ⟨?_,?_,?_⟩
  · intro s hs
    have H := (card_le_card (rep s)).trans (card_union_le _ _)
    have Hr : ((A.filter fun x => s-x ∈ A).card:ℝ) ≤
      ((C.filter fun x => s-x ∈ A).card:ℝ)+((L.filter fun x => s-x ∈ A).card:ℝ) := by
      exact_mod_cast H
    exact (by have p := popular s hs; have l := test1 s hs; linarith only [p,l,Hr])
  · have H := smoothed_difference_card C Q f τ (τ/2) n (by linarith) fn massf.le Cbig shiftf
    exact H.trans_eq (by rw [show τ-τ/2=τ/2 by ring]; ring)
  · have largeDiff (z : G) (hz : z ∈ S-Q) : δ/2*n ≤ finiteCorrelation f u z := by
      obtain ⟨s,hs,y,hy,rfl⟩ := Finset.mem_sub.mp hz
      have hh := (abs_le.mp (shiftcorr s y hy)).1
      have H := test2 s hs
      have h := mul_le_mul_of_nonneg_right eSmall n0.le
      linarith only [hh,H,h]
    have H := finite_level_card_le (S-Q) (finiteCorrelation f u) (δ/2*n) (n*n)
      (by positivity) (fun s => sum_nonneg fun x _ => mul_nonneg (fn x) (by unfold u; split <;> norm_num))
      largeDiff mC
    exact H.trans_eq (by field_simp [δ0.ne',n0.ne']; ring)

end PSCC
namespace PSCC
open Finset
open scoped ComplexConjugate

noncomputable section

theorem complexBohrAverage_real {G : Type*} [AddGroup G]
    (B : Finset G) (f : G → ℝ) (x : G) :
    complexBohrAverage B (fun z => (f z:ℂ)) x = (bohrAverage B f x:ℂ) := by
  unfold complexBohrAverage bohrAverage
  push_cast
  rfl

theorem cyclicSynthesis_real_coe {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (even : ∀ a, conj (c a) = c (-a)) (x : ZMod N) :
    ((cyclicSynthesis c x).re:ℂ) = cyclicSynthesis c x := by
  apply Complex.ext
  · simp
  · simp [(Complex.conj_eq_iff_im.mp (cyclicSynthesis_real c even x))]

/-- Pass from complex Parseval to the real counting norm for one or two
    rejection passes. -/
theorem real_bohrReject_spectral_norm {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : B.Nonempty) (c : ZMod N → ℂ) (even : ∀ a, conj (c a) = c (-a))
    (ε : ℝ) (p : ℕ) (hp : p=1 ∨ p=2)
    (close : ∀ a, c a ≠ 0 → ‖1-cyclicBohrMultiplier B a‖ ≤ ε) :
    let f := fun x => (cyclicSynthesis c x).re
    graphDot (bohrReject B p f) (bohrReject B p f) ≤
      ((p:ℝ)*ε)^2*(∑ x, ‖cyclicSynthesis c x‖^2) := by
  intro f
  have eqC : (fun x => (f x:ℂ)) = cyclicSynthesis c :=
    funext (cyclicSynthesis_real_coe c even)
  have cv (x : ZMod N) : (f x:ℂ) = cyclicSynthesis c x := congrFun eqC x
  have cone (x : ZMod N) : (bohrAverage B f x:ℂ) =
      complexBohrAverage B (cyclicSynthesis c) x := by
    rw [← complexBohrAverage_real,eqC]
  have ctwo (x : ZMod N) : (bohrAverage B (bohrAverage B f) x:ℂ) =
      complexBohrAverage B (complexBohrAverage B (cyclicSynthesis c)) x := by
    rw [← complexBohrAverage_real,funext cone]
  have absEq (y : ℝ) : ‖(y:ℂ)‖^2 = y^2 := by simp [Complex.norm_real,Real.norm_eq_abs]
  have hh : graphDot (bohrReject B p f) (bohrReject B p f) =
      ∑ x, ‖(bohrReject B p f x:ℂ)‖^2 := by
    unfold graphDot
    exact sum_congr rfl fun x _ => by rw [absEq,pow_two]
  rw [hh]
  rcases hp with rfl | rfl
  · simp only [bohrReject,bohrPower,Complex.ofReal_sub,cone,cv,Nat.cast_one,one_mul]
    exact cyclicBohrAverage_spectral_error B c ε close
  · simp only [bohrReject,bohrPower,Complex.ofReal_sub,ctwo,cv,Nat.cast_ofNat]
    exact cyclicBohrAverage_twice_error B hB c ε close

end

end PSCC
namespace PSCC
open Finset
open scoped ComplexConjugate

/-- Apply the graph estimate to a true spectral split of a real function.
    The only spectral input for the structured part is the multiplier
    estimate on its support. -/
theorem cyclic_bohr_test_independence {N : ℕ} [NeZero N]
    (B S E Q : Finset (ZMod N)) (hB : B.Nonempty) (hS : S.Nonempty)
    (u w : ZMod N → ℝ) (p : ℕ) (hp : p=1 ∨ p=2)
    (n e k ε : ℝ) (hn : 0 < n) (he : 0 ≤ e) (hk : 0 ≤ k)
    (ε0 : 0 ≤ ε) (small : (p:ℝ)*ε ≤ e/2)
    (gap : 0 < e^2/16-k)
    (sym : ∀ z ∈ B, -z ∈ B) (sq : ∀ a ∈ Q, -a ∈ Q)
    (wNorm : graphDot w w ≤ n) (uNorm : ∑ x, (u x)^2 ≤ n)
    (cClose : ∀ a ∉ Q, ‖1-cyclicBohrMultiplier B a‖ ≤ ε)
    (rsmall : ∀ d ∉ E,
      let r := fun x => (cyclicSynthesis (fun a =>
        if a ∈ Q then cyclicCoeffs (fun x => (u x:ℂ)) a else 0) x).re
      |graphDot r (fun x => r (x-d))| ≤ n*k)
    (indep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → s-t ∉ E)
    (exceptional : ∀ s ∈ S, e*n < |graphDot w (fun x => bohrReject B p u (s-x))|) :
    (S.card:ℝ) ≤ (e^2/16-k)⁻¹ := by
  classical
  let c := cyclicCoeffs (fun x => (u x:ℂ))
  let sC := fun a => if a ∈ Q then 0 else c a
  let rC := fun a => if a ∈ Q then c a else 0
  let f := fun x => (cyclicSynthesis sC x).re
  let r := fun x => (cyclicSynthesis rC x).re
  have inv : ∀ a, conj (c a) = c (-a) := cyclicCoeffs_real_conj u
  have invF : ∀ a, conj (sC a) = sC (-a) := by
    intro a
    by_cases h : a ∈ Q
    · simp [sC,h,sq a h]
    · have h' : -a ∉ Q := fun hn => h (by simpa using sq (-a) hn)
      simp [sC,h,h',inv]
  have sum_u : f+r=u := by
    funext x
    have H := cyclic_projection_split (fun x => (u x:ℂ)) Q x
    change cyclicSynthesis rC x + cyclicSynthesis sC x = (u x:ℂ) at H
    simpa [f,r,Complex.add_re,add_comm] using congrArg Complex.re H
  have energ : (∑ x, ‖cyclicSynthesis c x‖^2) ≤ n := by
    unfold c
    rw [cyclicCoeff_inversion]
    simpa [Complex.norm_real,Real.norm_eq_abs] using uNorm
  have er : (∑ x, ‖cyclicSynthesis rC x‖^2) ≤ n := (cyclicMasked_energy_le c Q).trans energ
  have ef : (∑ x, ‖cyclicSynthesis sC x‖^2) ≤ n := by
    have H := cyclicMasked_energy_le c ((univ : Finset (ZMod N))\Q)
    simpa [sC,ite_not] using H.trans energ
  have ir : ∀ a, conj (rC a) = rC (-a) := cyclicMasked_even c Q sq inv
  have rNorm : graphDot r r ≤ n := by
    calc
      _ = ∑ x, ‖cyclicSynthesis rC x‖^2 := by
        unfold graphDot r
        simp_rw [← pow_two]
        apply sum_congr rfl
        intro x _
        symm
        exact (congrArg (fun z : ℂ => ‖z‖^2) (cyclicSynthesis_real_coe rC ir x)).symm.trans
          (by simp [Complex.norm_real,Real.norm_eq_abs])
      _ ≤ _ := er
  have smNorm : graphDot (bohrReject B p f) (bohrReject B p f) ≤ (e/2)^2*n := by
    have H := real_bohrReject_spectral_norm B hB sC invF ε p hp (by
      intro a ha
      apply cClose a
      intro h
      exact ha (if_pos h))
    exact H.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) small 2) ef
      (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  apply bohr_test_independence B S E hB hS p f r w n e k hn he hk gap sym wNorm rNorm rsmall indep
  · intro s _
    exact smooth_test_from_norm w (bohrReject B p f) s n e hn.le he wNorm smNorm
  · simpa only [sum_u] using exceptional


end PSCC
