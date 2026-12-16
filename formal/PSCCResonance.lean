import PSCC
import PSCCFourierTail
import PSCCMerge
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral

namespace PSCC
open Finset MeasureTheory AddCircle
open scoped ENNReal

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Only the trivial character survives integration on the unit torus. -/
theorem torus_character_integral (n : ℤ) :
    (∫ x : UnitAddCircle, fourier n x) = if n=0 then (1:ℂ) else 0 := by
  classical
  by_cases hn : n=0
  · subst n
    simp [fourier_zero, Measure.real, AddCircle.measure_univ]
  · rw [if_neg hn]
    let a : UnitAddCircle := ((1:ℝ)/2/n : ℝ)
    have h := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle))
      (fun x : UnitAddCircle => fourier n x) a
    have H (x : UnitAddCircle) : fourier n (x+a) = -fourier n x :=
      fourier_add_half_inv_index hn zero_lt_one x
    simp_rw [H,integral_neg] at h
    exact (CharZero.neg_eq_self_iff.mp h)

theorem torus_character_mul_index (m u : ℤ) (x : UnitAddCircle) :
    fourier m (u • x) = fourier (m*u) x := by rw [fourier_apply,fourier_apply,mul_smul]

theorem torus_character_translate_term (m u : ℤ) (x t : UnitAddCircle) :
    fourier m (u • x-t) = fourier (m*u) x*fourier m (-t) := by
  have h (z w : UnitAddCircle) : fourier m (z+w) = fourier m z*fourier m w := by
    simp [fourier_apply,zsmul_add,toCircle_add,Circle.coe_mul]
  rw [sub_eq_add_neg,h,torus_character_mul_index]

theorem torus_character_sum {ι : Type*} (I : Finset ι) (n : ι → ℤ) (x : UnitAddCircle) :
    fourier (∑ i ∈ I, n i) x = ∏ i ∈ I, fourier (n i) x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [fourier_zero]
  | @insert i I hi ih => rw [sum_insert hi,prod_insert hi,fourier_add,ih]

/-- Integrating the finite product of trigonometric polynomials discards
    all nonresonant vectors, even after shifting each phase separately. -/
theorem torus_finite_product_resonance {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (k : β → ℤ) (c : β → ℂ) (u : ι → ℤ) (theta : ι → UnitAddCircle) :
    (∫ x : UnitAddCircle, ∏ i, ∑ b, c b*fourier (k b) (u i • x-theta i)) =
      ∑ a : ι → β, if (∑ i, k (a i)*u i)=0
        then ∏ i, c (a i)*fourier (k (a i)) (-theta i) else 0 := by
  classical
  let freq (a : ι → β) := ∑ i, k (a i)*u i
  let coef (a : ι → β) := ∏ i, c (a i)*fourier (k (a i)) (-theta i)
  have he (x : UnitAddCircle) :
      (∏ i, ∑ b, c b*fourier (k b) (u i • x-theta i)) =
        ∑ a, coef a*fourier (freq a) x := by
    rw [Fintype.prod_sum]
    apply sum_congr rfl
    intro a _
    unfold coef freq
    rw [torus_character_sum, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [torus_character_translate_term]
    ring
  simp_rw [he]
  have hi (a : ι → β) : Integrable (fun x : UnitAddCircle => coef a*fourier (freq a) x) :=
    (continuous_const.mul (fourier (freq a)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum univ (fun a _ => hi a)]
  apply sum_congr rfl
  intro a _
  rw [integral_const_mul,torus_character_integral]
  change coef a * (if freq a=0 then 1 else 0) = if freq a=0 then coef a else 0
  split <;> simp_all

end

end PSCC
namespace PSCC
open Finset MeasureTheory AddCircle Filter
open scoped ENNReal Topology

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Integration on the unit torus is continuous for the uniform norm. -/
noncomputable def torusIntegralCLM : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r f => integral_const_mul r _ }
    1 (by
      intro f
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      calc
        ‖(∫ x, f x)‖ ≤ ∫ x, ‖f x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _x : UnitAddCircle, ‖f‖ := by
          apply integral_mono
            (f.continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (integrable_const _)
          intro x
          exact ContinuousMap.norm_coe_le_norm f x
        _ = _ := by simp [Measure.real,AddCircle.measure_univ])

/-- Uniformly convergent one-coordinate functions can be multiplied after
    composing with the affine phases, then integrated without loss of convergence. -/
theorem torus_product_integral_tendsto {ι β : Type*} [Fintype ι]
    (l : Filter β) (f : β → C(UnitAddCircle, ℂ)) (g : C(UnitAddCircle, ℂ))
    (hf : Tendsto f l (𝓝 g)) (u : ι → ℤ) (theta : ι → UnitAddCircle) :
    Tendsto (fun n => ∫ x : UnitAddCircle, ∏ i, f n (u i • x-theta i)) l
      (𝓝 (∫ x : UnitAddCircle, ∏ i, g (u i • x-theta i))) := by
  let p (i : ι) : C(UnitAddCircle, UnitAddCircle) :=
    ⟨fun x => u i • x-theta i, (continuous_id.zsmul _).sub continuous_const⟩
  have prod_lim : Tendsto (fun n => ∏ i, (f n).comp (p i)) l (𝓝 (∏ i, g.comp (p i))) := by
    exact tendsto_finset_prod _ (fun i _ =>
      ((ContinuousMap.continuous_precomp (p i)).tendsto g).comp hf)
  have h := (torusIntegralCLM.continuous.tendsto _).comp prod_lim
  simpa [Function.comp_def, torusIntegralCLM, p, ContinuousMap.prod_apply] using h

end

end PSCC
namespace PSCC
open Finset MeasureTheory AddCircle Filter
open scoped ENNReal Topology

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Finite Fourier approximants satisfy the desired resonance lower bound
    from their zero coefficient, total coefficient budget, and tail.
    No assumption about convergence is needed here. -/
theorem torus_partial_alignment_integral_bound (D : ℕ) (u : Fin D → ℤ)
    (theta : Fin D → UnitAddCircle) (R : ℤ)
    (indep : shortIndependent R u)
    (K : Finset ℤ) (hz : 0 ∈ K) (c : ℤ → ℝ) (err : ℝ)
    (hc : ∀ n ∈ K, 0 ≤ c n) (hmass : ∑ n ∈ K, c n ≤ 1)
    (htail : (∑ n ∈ K.filter (fun n => R < |n|), c n) ≤ err) :
    (c 0)^D - (D:ℝ)*err ≤
      (∫ x : UnitAddCircle, ∏ i : Fin D, ∑ n ∈ K,
        (c n : ℂ)*fourier n (u i • x-theta i)).re := by
  classical
  let V := Fin D → ↥K
  let a₀ : V := fun _ => ⟨0,hz⟩
  let freq (a : V) := ∑ i, (a i).val*u i
  let coef (a : V) := ∏ i, (c (a i).val : ℂ)*fourier (a i).val (-theta i)
  let S := ((univ : Finset V).erase a₀).filter (fun a => freq a = 0)
  let T : Finset ↥K := univ.filter (fun n => R < |n.val|)
  have eqIntegral : (∫ x : UnitAddCircle, ∏ i : Fin D, ∑ n ∈ K,
        (c n : ℂ)*fourier n (u i • x-theta i)) =
      ∑ a : V, if freq a = 0 then coef a else 0 := by
    calc
      _ = ∫ x : UnitAddCircle, ∏ i : Fin D, ∑ n : ↥K,
          (c n.val : ℂ)*fourier n.val (u i • x-theta i) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => prod_congr rfl fun i _ =>
          (Finset.sum_coe_sort K (fun n => (c n : ℂ)*fourier n (u i • x-theta i))).symm
      _ = _ := torus_finite_product_resonance (fun n : ↥K => n.val)
        (fun n => (c n.val : ℂ)) u theta
  have split : (∑ a : V, if freq a = 0 then coef a else 0) =
      (∑ a ∈ S, coef a) + (c 0 : ℂ)^D := by
    rw [← sum_erase_add _ _ (mem_univ a₀)]
    simp only [freq, a₀, zero_mul, sum_const_zero, if_pos]
    have eqS : (∑ a ∈ (univ : Finset V).erase a₀, if freq a = 0 then coef a else 0)
        = (∑ a ∈ S, coef a) := by
      unfold S
      rw [sum_filter]
    rw [eqS]
    simp [coef,a₀,fourier_zero]
  have outside : ∀ a ∈ S, ∃ i, a i ∈ T := by
    intro a ha
    obtain ⟨hne,hfreq⟩ := mem_filter.mp ha
    have nonzero : ∃ i, (a i).val ≠ 0 := by
      apply Classical.byContradiction
      intro h
      have eq : a=a₀ := funext fun i => Subtype.ext (not_not.mp (not_exists.mp h i))
      exact (ne_of_mem_erase hne) eq
    obtain ⟨i,hi⟩ := resonant_has_large_coefficient R u (fun i => (a i).val) indep hfreq nonzero
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have massT : (∑ b ∈ T, c b.val) ≤ err := by
    unfold T
    rw [sum_filter]
    rw [Finset.sum_coe_sort K (fun n => if R < |n| then c n else 0), ← sum_filter]
    exact htail
  have massS : (∑ a ∈ S, ∏ i, c (a i).val) ≤ (D:ℝ)*err := by
    have bound := fourier_tail_union_le (fun (_ : Fin D) (b : ↥K) => c b.val)
      (fun _ => T) (fun _ b => hc b.val b.property)
      (fun _ => by rw [Finset.sum_coe_sort]; exact hmass) S outside
    refine bound.trans ?_
    simpa using sum_le_sum (s := (univ : Finset (Fin D))) (fun _ _ => massT)
  have lower (a : V) : -(∏ i, c (a i).val) ≤ (coef a).re := by
    have eqNorm : ‖coef a‖ = ∏ i, c (a i).val := by
      unfold coef
      rw [norm_prod]
      apply prod_congr rfl
      intro i _
      simp [norm_mul, Complex.norm_real, abs_of_nonneg (hc _ (a i).property),fourier_apply]
    rw [← eqNorm]
    exact (neg_le_neg (Complex.abs_re_le_norm _)).trans (neg_abs_le _)
  rw [eqIntegral,split,Complex.add_re,← Complex.ofReal_pow,Complex.ofReal_re]
  have hl := sum_le_sum (s := S) (fun a _ => lower a)
  rw [sum_neg_distrib] at hl
  have rsum : (∑ a ∈ S, coef a).re = ∑ a ∈ S, (coef a).re :=
    map_sum Complex.reCLM _ _
  rw [rsum]
  linarith only [massS,hl]

end

end PSCC
namespace PSCC
open Finset MeasureTheory AddCircle Filter
open scoped ENNReal Topology

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Resonance lower bound for the actual integral, passing from finite
    truncations by uniform Fourier convergence. -/
theorem torus_alignment_integral_bound (D : ℕ) (u : Fin D → ℤ)
    (theta : Fin D → UnitAddCircle) (R : ℤ)
    (indep : shortIndependent R u)
    (f : C(UnitAddCircle, ℂ)) (c : ℤ → ℝ) (err : ℝ)
    (coeff : ∀ n, fourierCoeff f n = (c n : ℂ))
    (summ : Summable (fourierCoeff f))
    (hc : ∀ n, 0 ≤ c n)
    (hmass : ∀ K : Finset ℤ, ∑ n ∈ K, c n ≤ 1)
    (htail : ∀ K : Finset ℤ, (∑ n ∈ K.filter (fun n => R < |n|), c n) ≤ err) :
    (c 0)^D - (D:ℝ)*err ≤
      (∫ x : UnitAddCircle, ∏ i : Fin D, f (u i • x-theta i)).re := by
  classical
  let trunc (K : Finset ℤ) : C(UnitAddCircle, ℂ) := ∑ n ∈ K, (c n : ℂ) • fourier n
  have limit : Tendsto trunc atTop (𝓝 f) := by
    have H := hasSum_fourier_series_of_summable summ
    simp_rw [coeff] at H
    exact H
  have h := torus_product_integral_tendsto atTop trunc f limit u theta
  apply ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp h)
  filter_upwards [eventually_ge_atTop ({0} : Finset ℤ)] with K hK
  have h0 : 0 ∈ K := hK (mem_singleton_self _)
  have hpart := torus_partial_alignment_integral_bound D u theta R indep K h0 c err
    (fun n _ => hc n) (hmass K) (htail K)
  simpa [Function.comp_def, trunc, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using hpart

end

end PSCC
namespace PSCC
open Finset MeasureTheory AddCircle Filter
open scoped ENNReal Topology

noncomputable section

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- An elementary summability test for the tent coefficients. -/
theorem inverse_square_coefficient_summable (a : ℤ → ℂ) (q : ℝ)
    (bound : ∀ n ≠ 0, ‖a n‖ ≤ (1/q)/((n:ℝ)^2)) :
    Summable a := by
  have hh : Summable (fun n : ℤ => 1/(n:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have hg : Summable (fun n : ℤ => (1/q)/((n:ℝ)^2)) := by
    simpa [div_eq_mul_inv] using hh.mul_left (1/q)
  apply Summable.of_norm_bounded_eventually _ hg
  have eventually : ∀ᶠ n : ℤ in cofinite, n ≠ 0 := by
    exact (Set.finite_singleton (0:ℤ)).compl_mem_cofinite
  exact eventually.mono bound

/-- Once a nonnegative tent coefficient series is known to converge,
    evaluation at the origin identifies its total mass as one. -/
theorem torus_coeff_partial_mass (f : C(UnitAddCircle, ℂ)) (c : ℤ → ℝ)
    (summ : Summable (fourierCoeff f))
    (coeff : ∀ n, fourierCoeff f n = (c n : ℂ))
    (h0 : f 0 = 1) (nonneg : ∀ n, 0 ≤ c n) (K : Finset ℤ) :
    ∑ n ∈ K, c n ≤ 1 := by
  have hs := has_pointwise_sum_fourier_series_of_summable summ 0
  simp_rw [coeff, fourier_eval_zero, smul_eq_mul, mul_one, h0] at hs
  have h := Complex.reCLM.hasSum hs
  have hc : HasSum c 1 := by simpa using h
  exact (hc.summable.sum_le_tsum K (fun n _ => nonneg n)).trans_eq hc.tsum_eq

theorem finite_inverse_square_coefficient_tail (c : ℤ → ℝ) (q : ℝ)
    (hq : 0 < q) (R : ℕ) (hR : 0 < R)
    (bound : ∀ n ≠ 0, c n ≤ (1/q)/((n:ℝ)^2)) (K : Finset ℤ) :
    (∑ n ∈ K.filter (fun n => (R:ℤ) < |n|), c n) ≤ 2/(q*(R:ℝ)) := by
  let S := K.filter (fun n => (R:ℤ) < |n|)
  let T := S.sup Int.natAbs + 1
  have rangeS (n : ℤ) (hn : n ∈ S) : R < n.natAbs ∧ n.natAbs < T := by
    have low := (mem_filter.mp hn).2
    rw [← Int.natCast_natAbs n] at low
    refine ⟨by exact_mod_cast low, ?_⟩
    exact Nat.lt_succ_of_le (le_sup (s := S) (f := Int.natAbs) hn)
  have hc (n : ℤ) (hn : n ∈ S) : c n ≤ (1/q)/((n.natAbs:ℝ)^2) := by
    have nnz : n ≠ 0 := by
      intro e
      subst n
      exact (Nat.not_lt_zero R) (rangeS 0 hn).1
    have he : ((n.natAbs:ℝ)^2) = (n:ℝ)^2 := by
      have hh : (n.natAbs:ℝ) = |(n:ℝ)| := by
        simpa only [Int.cast_natCast, Int.cast_abs] using
          congrArg (fun z : ℤ => (z:ℝ)) (Int.natCast_natAbs n)
      rw [hh,sq_abs]
    rw [he]
    exact bound n nnz
  exact signed_fourier_tail_bound R T hR q hq S c rangeS hc

end

end PSCC
