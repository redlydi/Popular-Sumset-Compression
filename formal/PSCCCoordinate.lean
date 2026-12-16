import PSCCAffine
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable section

local instance : IsFiniteMeasure unitTorusPairVolume where
  measure_univ_lt_top := by rw [unitTorusPairVolume_univ]; simp

def acceptedInArc (x : ℤ) (a r : ℝ) : Set (UnitTorus × UnitTorus) :=
  torusPosition x ⁻¹' unitTorusArc a r

theorem acceptedInArc_measurable (x : ℤ) (a r : ℝ) :
    MeasurableSet (acceptedInArc x a r) := by
  apply (unitTorusArc_measurable a r).preimage
  have hc : Continuous (torusPosition x) := (continuous_fst.zsmul x).add continuous_snd
  exact hc.measurable

def arcIndicator (x : ℤ) (a r : ℝ) (p : UnitTorus × UnitTorus) : ℝ :=
  (acceptedInArc x a r).indicator (fun _ => 1) p

theorem arcIndicator_integrable (x : ℤ) (a r : ℝ) :
    Integrable (arcIndicator x a r) unitTorusPairVolume :=
  (integrable_const 1).indicator (acceptedInArc_measurable x a r)

private theorem arcIndicator_sq_eq (x : ℤ) (a r : ℝ) (p : UnitTorus × UnitTorus) :
    (arcIndicator x a r p)^2 = arcIndicator x a r p := by
  classical
  by_cases h : p ∈ acceptedInArc x a r <;> simp [arcIndicator, h]

private theorem arcIndicator_mul (x y : ℤ) (a r : ℝ) :
    (fun p => arcIndicator x a r p*arcIndicator y a r p) =
      (acceptedInArc x a r ∩ acceptedInArc y a r).indicator (fun _ => (1:ℝ)) := by
  classical
  funext p
  by_cases h : p ∈ acceptedInArc x a r <;> by_cases hy : p ∈ acceptedInArc y a r <;>
    simp [arcIndicator, h, hy]

theorem arcIndicator_mul_integrable (x y : ℤ) (a r : ℝ) :
    Integrable (fun p => arcIndicator x a r p*arcIndicator y a r p) unitTorusPairVolume := by
  rw [arcIndicator_mul]
  exact (integrable_const 1).indicator ((acceptedInArc_measurable x a r).inter
    (acceptedInArc_measurable y a r))

theorem arcIndicator_integral (x : ℤ) (a r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∫ p, arcIndicator x a r p ∂unitTorusPairVolume) = r := by
  unfold arcIndicator
  rw [integral_indicator (acceptedInArc_measurable x a r), setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  unfold acceptedInArc
  rw [torus_arc_marginal_prob x a r h1, ENNReal.toReal_ofReal h0]

theorem arcIndicator_mul_integral (x y : ℤ) (a r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    (∫ p, arcIndicator x a r p*arcIndicator y a r p ∂unitTorusPairVolume) =
      if x=y then r else r*r := by
  classical
  by_cases h : x=y
  · subst y
    rw [if_pos rfl]
    simp_rw [← pow_two, arcIndicator_sq_eq]
    exact arcIndicator_integral x a r h0 h1
  · rw [if_neg h, arcIndicator_mul, integral_indicator
      ((acceptedInArc_measurable x a r).inter (acceptedInArc_measurable y a r)),
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    unfold acceptedInArc
    rw [torus_arc_joint_prob x y h a a r r h1 h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal h0]

end

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable section

local instance : IsFiniteMeasure unitTorusPairVolume where
  measure_univ_lt_top := by rw [unitTorusPairVolume_univ]; simp

/-- Exact first and second moments for the number of centres entering a
    particular arc on one fresh coordinate. -/
theorem torus_coordinate_moments (I : Family) (a r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    let count := fun p => ∑ x ∈ I, arcIndicator x a r p
    let m := (I.card : ℝ)*r
    (∫ p, count p ∂unitTorusPairVolume) = m ∧
      Integrable (fun p => (count p-m)^2) unitTorusPairVolume ∧
      (∫ p, (count p-m)^2 ∂unitTorusPairVolume) = m*(1-r) := by
  classical
  intro count m
  have intC : Integrable count unitTorusPairVolume :=
    integrable_finset_sum I (fun i _ => arcIndicator_integrable i a r)
  have exC : (∫ p, count p ∂unitTorusPairVolume) = m := by
    unfold count m
    rw [integral_finset_sum I (fun i _ => arcIndicator_integrable i a r)]
    simp [arcIndicator_integral, hr0, hr1]
  have intInner (i : ℤ) :
      Integrable (fun p => ∑ j ∈ I, arcIndicator i a r p*arcIndicator j a r p)
        unitTorusPairVolume :=
    integrable_finset_sum I (fun j _ => arcIndicator_mul_integrable i j a r)
  have idSq : (fun p => (count p)^2) =
      fun p => ∑ i ∈ I, ∑ j ∈ I, arcIndicator i a r p*arcIndicator j a r p := by
    funext p
    unfold count
    simp_rw [pow_two, sum_mul, mul_sum]
  have intSq : Integrable (fun p => (count p)^2) unitTorusPairVolume := by
    rw [idSq]
    exact integrable_finset_sum I (fun i _ => intInner i)
  have inside (i : ℤ) (hi : i ∈ I) :
      (∫ p, ∑ j ∈ I, arcIndicator i a r p*arcIndicator j a r p ∂unitTorusPairVolume) =
       (I.card : ℝ)*(r*r)+(r-r*r) := by
    rw [integral_finset_sum I (fun j _ => arcIndicator_mul_integrable i j a r)]
    simp_rw [arcIndicator_mul_integral _ _ a r hr0 hr1]
    have eq (j : ℤ) : (if i=j then r else r*r) = r*r+(if i=j then r-r*r else 0) := by
      split <;> ring
    simp_rw [eq]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    simp [eq_comm, hi]
  have exSq : (∫ p, (count p)^2 ∂unitTorusPairVolume) =
      m^2 + (I.card : ℝ)*(r-r*r) := by
    rw [idSq, integral_finset_sum I (fun i _ => intInner i),
      sum_congr rfl inside, sum_const, nsmul_eq_mul]
    unfold m
    ring
  have idVar : (fun p => (count p-m)^2) =
      fun p => (count p)^2-(2*m)*count p + m^2 := by funext p; ring
  have intMiddle := intC.const_mul (2*m)
  have hconst : Integrable (fun _p : UnitTorus × UnitTorus => m^2) unitTorusPairVolume :=
    integrable_const _
  refine ⟨exC, ?_, ?_⟩
  · rw [idVar]
    exact (intSq.sub intMiddle).add hconst
  · rw [idVar]
    have ha := integral_add (intSq.sub intMiddle) hconst
    simp only [Pi.sub_apply] at ha
    rw [ha, integral_sub intSq intMiddle, integral_const_mul, integral_const, measureReal_def,
      unitTorusPairVolume_univ, ENNReal.toReal_one, one_smul, exSq, exC]
    unfold m
    ring

end

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable section

local instance : IsFiniteMeasure unitTorusPairVolume where
  measure_univ_lt_top := by rw [unitTorusPairVolume_univ]; simp

/-- Chebyshev bound in the exact continuous model of the paper, before
    conditioning on the frequency-alignment event. -/
theorem torus_coordinate_failure (I : Family) (a r d : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 < d) (hm : 0 < (I.card : ℝ)*r) :
    let m := (I.card : ℝ)*r
    unitTorusPairVolume
      {p | (∑ x ∈ I, arcIndicator x a r p) ≤ (1-1/(3*d))*m} ≤
      ENNReal.ofReal (9*d^2/m) := by
  intro m
  let count := fun p => ∑ x ∈ I, arcIndicator x a r p
  let B := {p | count p ≤ (1-1/(3*d))*m}
  let threshold := m/(3*d)
  have thpos : 0 < threshold := by dsimp [threshold]; positivity
  obtain ⟨_, ivar, evar⟩ := torus_coordinate_moments I a r hr0 hr1
  let f := fun p => (threshold^2)⁻¹*(count p-m)^2
  have intF : Integrable f unitTorusPairVolume := ivar.const_mul _
  have bad (p) (hp : p ∈ B) : 1 ≤ f p := by
    change count p ≤ (1-1/(3*d))*m at hp
    have rwrite : (1-1/(3*d))*m = m-threshold := by unfold threshold; ring
    rw [rwrite] at hp
    have le : threshold ≤ m-count p := by linarith
    have hquad := pow_le_pow_left₀ thpos.le le 2
    have he : (m-count p)^2 = (count p-m)^2 := by ring
    rw [he] at hquad
    unfold f
    rw [← div_eq_inv_mul]
    exact (one_le_div (pow_pos thpos 2)).mpr hquad
  have hmass := intF.measure_le_integral
    (Filter.Eventually.of_forall (fun p => by dsimp [f]; positivity)) bad
  have hex : (∫ p, f p ∂unitTorusPairVolume) ≤ 9*d^2/m := by
    unfold f
    rw [integral_const_mul, evar]
    calc
      _ ≤ (threshold^2)⁻¹*m := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        change m*(1-r) ≤ m
        exact mul_le_of_le_one_right hm.le (by linarith only [hr0])
      _ = _ := by unfold threshold; field_simp; ring
  exact hmass.trans (ENNReal.ofReal_le_ofReal hex)

end

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- After imposing alignment on this coordinate, its failure bound is
    divided by this coordinate's alignment probability only. -/
theorem torus_coordinate_conditioned_failure (I : Family) (a r d p : ℝ)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hd : 0 < d) (hp : 0 < p)
    (hm : 0 < (I.card : ℝ)*r) (A : Set (UnitTorus × UnitTorus))
    (hA : p ≤ unitTorusPairVolume.real A) :
    let m := (I.card : ℝ)*r
    unitTorusPairVolume.real
      (A ∩ {z | (∑ x ∈ I, arcIndicator x a r z) ≤ (1-1/(3*d))*m}) /
       unitTorusPairVolume.real A ≤ (9*d^2/m)/p := by
  intro m
  let B := {z | (∑ x ∈ I, arcIndicator x a r z) ≤ (1-1/(3*d))*m}
  let U := 9*d^2/m
  have U0 : 0 ≤ U := by dsimp [U,m]; positivity
  have hB : unitTorusPairVolume B ≤ ENNReal.ofReal U :=
    torus_coordinate_failure I a r d hr0 hr1 hd hm
  have hmass : unitTorusPairVolume (A ∩ B) ≤ ENNReal.ofReal U :=
    (measure_mono Set.inter_subset_right).trans hB
  have realMass : unitTorusPairVolume.real (A ∩ B) ≤ U := by
    unfold Measure.real
    rw [← ENNReal.toReal_ofReal U0]
    exact ENNReal.toReal_mono (by simp) hmass
  exact (div_le_div_of_nonneg_right realMass (hp.trans_le hA).le).trans
    (div_le_div_of_nonneg_left U0 hp hA)

end PSCC
