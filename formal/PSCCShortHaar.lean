import PSCCShort
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Finset
open scoped ENNReal BigOperators

namespace PSCC

attribute [local instance] Real.fact_zero_lt_one

def unitTorusZsmulHom (d : ℤ) : UnitAddCircle →+ UnitAddCircle where
  toFun x := d • x
  map_zero' := smul_zero d
  map_add' _ _ := zsmul_add _ _ _

theorem unitTorus_zsmul_preserving {d : ℤ} (hd : d ≠ 0) :
    MeasurePreserving (unitTorusZsmulHom d) volume volume :=
  AddMonoidHom.measurePreserving (continuous_id.zsmul d)
    (DivisibleBy.surjective_smul UnitAddCircle ℤ hd) rfl

theorem unitTorus_bad_distance_measure (d : ℤ) (hd : d ≠ 0) (r : ℝ) :
    (volume : Measure UnitAddCircle) (unitTorusZsmulHom d ⁻¹' Metric.closedBall 0 r) =
      ENNReal.ofReal (min 1 (2 * r)) := by
  rw [(unitTorus_zsmul_preserving hd).measure_preimage
    measurableSet_closedBall.nullMeasurableSet]
  exact AddCircle.volume_closedBall 1 r

theorem exists_torus_separation_point (D : Finset ℤ) (hD : ∀ d ∈ D, d ≠ 0)
    (r : ℝ) (_hr : 0 ≤ r) (small : (D.card : ℝ) * (2 * r) < 1) :
    ∃ t : UnitAddCircle, ∀ d ∈ D, r < ‖unitTorusZsmulHom d t‖ := by
  let μ : Measure UnitAddCircle := volume
  let B := fun d : ℤ => unitTorusZsmulHom d ⁻¹' Metric.closedBall 0 r
  have hB : μ (⋃ d ∈ D, B d) < 1 := by
    calc
      _ ≤ ∑ d ∈ D, μ (B d) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _d ∈ D, ENNReal.ofReal (2*r) := by
        apply sum_le_sum
        intro d hd
        rw [show μ (B d) =
          ENNReal.ofReal (min 1 (2*r)) from unitTorus_bad_distance_measure d (hD d hd) r]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)
      _ = ENNReal.ofReal ((D.card : ℝ) * (2*r)) := by
        rw [sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr small
  have hex : ∃ t : UnitAddCircle, t ∉ ⋃ d ∈ D, B d := by
    by_contra h
    have hu : (⋃ d ∈ D, B d) = univ := eq_univ_of_forall fun t => Classical.not_not.mp (fun hn => h ⟨t, hn⟩)
    change (volume : Measure UnitAddCircle) (⋃ d ∈ D, B d) < 1 at hB
    rw [hu, UnitAddCircle.measure_univ] at hB
    exact (lt_irrefl _ hB)
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  intro d hd
  apply lt_of_not_ge
  intro hn
  apply ht
  apply Set.mem_iUnion_of_mem d
  apply Set.mem_iUnion_of_mem hd
  change dist (unitTorusZsmulHom d t) 0 ≤ r
  rwa [dist_zero_right]


theorem exists_torus_separation (D : Finset ℤ) (hD : ∀ d ∈ D, d ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) (small : (D.card : ℝ) * (2 * r) < 1) :
    ∃ a : ℝ, ∀ d ∈ D, ∀ k : ℤ, r < |a * d - k| := by
  obtain ⟨t, ht⟩ := exists_torus_separation_point D hD r hr small
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective t
  refine ⟨a, ?_⟩
  intro d hd k
  have he : unitTorusZsmulHom d t = ((a * d : ℝ) : UnitAddCircle) := by
    rw [← ha]
    change d • (a : UnitAddCircle) = _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_comm]
  have hn := ht d hd
  rw [he] at hn
  rw [AddCircle.norm_eq] at hn
  simp only [inv_one, one_mul, mul_one] at hn
  exact hn.trans_le (round_le _ _)

end PSCC


namespace PSCC
open Finset
open scoped Pointwise

/-- The actual separating integer model, with the original factor ten
    in the width. This chooses the parameter rather than assuming it. -/
theorem short_model_exists (A : Family) (hA : A.Nonempty) :
    let M : ℤ := 10*((A+A)-(A+A)).card
    ∃ α : ℝ, (0 < M) ∧ Set.InjOn (model α M) ↑A ∧
      (∀ x ∈ A, 0 ≤ model α M x ∧ model α M x < M) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
        model α M x + model α M y = model α M u + model α M v → x+y=u+v) := by
  classical
  intro M
  let D0 := (A+A)-(A+A)
  let D := D0.erase 0
  obtain ⟨a, ha⟩ := hA
  have a2 : a+a ∈ A+A := add_mem_add ha ha
  have zero_mem : (0:ℤ) ∈ D0 := by
    change (0:ℤ) ∈ (A+A)-(A+A)
    simpa only [sub_self] using Finset.sub_mem_sub a2 a2
  have d0pos : (0:ℝ) < D0.card := by exact_mod_cast card_pos.mpr ⟨0,zero_mem⟩
  have d0posn : 0 < D0.card := card_pos.mpr ⟨0,zero_mem⟩
  have Mpos : 0 < M := by
    change 0 < 10*(D0.card:ℤ)
    exact mul_pos (by decide) (by exact_mod_cast d0posn)
  have MR : (M:ℝ) = 10*(D0.card:ℝ) := by
    change ((10*(D0.card:ℤ):ℤ):ℝ) = _
    push_cast
    ring
  have Mp : (0:ℝ) < M := by exact_mod_cast Mpos
  have Dsize : (D.card:ℝ) ≤ D0.card := by exact_mod_cast card_erase_le (s := D0) (a := 0)
  have bound : (D.card:ℝ)*(2*(2/(M:ℝ))) < 1 := by
    calc
      _ ≤ (D0.card:ℝ)*(2*(2/(M:ℝ))) :=
        mul_le_mul_of_nonneg_right Dsize (by positivity)
      _ = 2/5 := by rw [MR]; field_simp; ring
      _ < _ := by norm_num
  obtain ⟨α,hα⟩ := exists_torus_separation D (fun d hd => (mem_erase.mp hd).1)
    (2/(M:ℝ)) (by positivity) bound
  have sep (x : ℤ) (hx : x ∈ A) (y : ℤ) (hy : y ∈ A)
      (u : ℤ) (hu : u ∈ A) (v : ℤ) (hv : v ∈ A) (hne : x+y≠u+v) (k : ℤ) :
      2 ≤ |(M:ℝ)*(α*((x:ℝ)+y-u-v)-k)| := by
    let d := x+y-(u+v)
    have hd0 : d ∈ D0 := Finset.sub_mem_sub (Finset.add_mem_add hx hy) (Finset.add_mem_add hu hv)
    have hd : d ∈ D := mem_erase.mpr ⟨sub_ne_zero.mpr hne,hd0⟩
    have h := hα d hd k
    have eq : (d:ℝ) = (x:ℝ)+y-u-v := by unfold d; push_cast; ring
    rw [eq] at h
    rw [abs_mul,abs_of_pos Mp,mul_comm]
    exact ((div_le_iff₀ Mp).mp h.le)
  refine ⟨α,Mpos,model_injOn_of_separation A α M sep,
    fun x _ => model_mem_range α M x Mpos,?_⟩
  intro x hx y hy u hu v hv e
  exact model_no_false_sums α M x y u v (sep x hx y hy u hu v hv) e

end PSCC
namespace PSCC
open Finset
open scoped Pointwise

/-- Apply a short-instance solver to the selected model and pull the same
    small subset back for every target in the group. -/
theorem short_group_lift (A X S : Family) (δ : ℝ) (K : ℕ)
    (hA : A.Nonempty) (hX : X.Nonempty) (subX : X ⊆ A) (hd : 0 < δ)
    (popular : ∀ s ∈ S, δ*A.card ≤ ((partners A s).card : ℝ))
    (loss : ∀ s ∈ S, ((partners A s \ X).card : ℝ) ≤ δ*A.card/4)
    (solve : ∀ F : Family, F ⊆ Ico 0 (10*((X+X)-(X+X)).card : ℤ) →
      F.card = X.card → ∃ B ⊆ F, B.card ≤ K ∧ Covers F B (δ/8)) :
    ∃ B ⊆ X, B.card ≤ K ∧ ∀ s ∈ S, ∃ x ∈ B, ∃ y ∈ B, x+y=s := by
  classical
  let M : ℤ := 10*((X+X)-(X+X)).card
  obtain ⟨α, _, inj, rangeX, eq⟩ := short_model_exists X hX
  let f := model α M
  let F := X.image f
  have limit : F ⊆ Ico 0 M := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_Ico.mpr (rangeX x hx)
  obtain ⟨B,hBF,hsize,hcov⟩ := solve F limit (card_image_of_injOn inj)
  let B' := X.filter fun x => f x ∈ B
  have hcard : B'.card = B.card := model_pullback_card X B f inj hBF
  refine ⟨B',filter_subset _ _,hcard.trans_le hsize,?_⟩
  intro s hs
  obtain ⟨x,hx,hheavy⟩ := model_transfer A X s M δ α hA hd subX inj (popular s hs) (loss s hs)
  obtain ⟨a,ha,b,hb,hsum⟩ := hcov _ hheavy
  obtain ⟨a',ha',rfl⟩ := mem_image.mp (hBF ha)
  obtain ⟨b',hb',rfl⟩ := mem_image.mp (hBF hb)
  obtain ⟨hx0,hx1⟩ := mem_filter.mp hx
  refine ⟨a',mem_filter.mpr ⟨ha',ha⟩,b',mem_filter.mpr ⟨hb',hb⟩,?_⟩
  have same := eq a' ha' b' hb' x hx0 (s-x) hx1 hsum
  omega

end PSCC
