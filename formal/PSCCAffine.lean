import PSCC
import Mathlib.Topology.Instances.AddCircle
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace PSCC

/-- Two distinct integer test positions determine a surjective affine pair map
as soon as multiplication by their difference is surjective in the target. -/
theorem affine_pair_surjective_of_zsmul {G : Type*} [AddCommGroup G]
    (x y : ℤ)
    (hs : Function.Surjective (fun a : G => (y-x) • a)) :
    Function.Surjective (fun p : G × G => (x • p.1 + p.2, y • p.1 + p.2)) := by
  rintro ⟨u,v⟩
  obtain ⟨a, ha⟩ := hs (v-u)
  change (y-x) • a = v-u at ha
  rw [sub_zsmul] at ha
  refine ⟨(a, u - x • a), ?_⟩
  apply Prod.ext
  · change x • a + (u - x • a) = u
    abel
  · change y • a + (u - x • a) = v
    calc
      _ = (y • a - x • a) + u := by abel
      _ = v := by rw [sub_eq_add_neg, ha, sub_add_cancel]

def affinePairHom {G : Type*} [AddCommGroup G] (x y : ℤ) :
    G × G →+ G × G where
  toFun p := (x • p.1 + p.2, y • p.1 + p.2)
  map_zero' := by simp
  map_add' p q := by
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, zsmul_add] <;> abel

theorem affinePairHom_continuous {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] (x y : ℤ) :
    Continuous (affinePairHom (G := G) x y) := by
  change Continuous (fun p : G × G => (x • p.1 + p.2, y • p.1 + p.2))
  exact ((continuous_fst.zsmul x).add continuous_snd).prodMk
    ((continuous_fst.zsmul y).add continuous_snd)

theorem torus_affine_pair_surjective (x y : ℤ) (hxy : x ≠ y) :
    Function.Surjective (affinePairHom (G := AddCircle (1 : ℝ)) x y) := by
  apply affine_pair_surjective_of_zsmul
  exact DivisibleBy.surjective_smul (AddCircle (1 : ℝ)) ℤ (sub_ne_zero.mpr hxy.symm)

open MeasureTheory
open scoped ENNReal

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

abbrev UnitTorus := AddCircle (1 : ℝ)

noncomputable def unitTorusPairVolume : Measure (UnitTorus × UnitTorus) :=
  (volume : Measure UnitTorus).prod volume

theorem unitTorusPairVolume_univ : unitTorusPairVolume Set.univ = 1 := by
  unfold unitTorusPairVolume
  rw [← Set.univ_prod_univ, Measure.prod_prod]
  simp [unitTorusPairVolume, AddCircle.measure_univ]

theorem torus_affine_pair_measurePreserving (x y : ℤ) (hxy : x ≠ y) :
    MeasurePreserving (affinePairHom (G := UnitTorus) x y)
      unitTorusPairVolume unitTorusPairVolume := by
  letI : unitTorusPairVolume.IsAddHaarMeasure := by
    unfold unitTorusPairVolume
    infer_instance
  exact AddMonoidHom.measurePreserving (affinePairHom_continuous x y)
    (torus_affine_pair_surjective x y hxy) rfl

theorem torus_affine_pair_prob (x y : ℤ) (hxy : x ≠ y)
    {s t : Set UnitTorus} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    unitTorusPairVolume (affinePairHom (G := UnitTorus) x y ⁻¹' (s ×ˢ t)) =
      (volume : Measure UnitTorus) s * volume t := by
  rw [(torus_affine_pair_measurePreserving x y hxy).measure_preimage ((hs.prod ht).nullMeasurableSet)]
  exact Measure.prod_prod s t

end PSCC

namespace PSCC
open MeasureTheory

noncomputable def torusPosition (x : ℤ) (p : UnitTorus × UnitTorus) : UnitTorus := x • p.1 + p.2

theorem torus_position_marginal (x : ℤ) {s : Set UnitTorus} (hs : MeasurableSet s) :
    unitTorusPairVolume (torusPosition x ⁻¹' s) = (volume : Measure UnitTorus) s := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hx : x ≠ x+1 := by omega
  have h := torus_affine_pair_prob x (x+1) hx hs MeasurableSet.univ
  have eqSet : affinePairHom (G := UnitTorus) x (x+1) ⁻¹' (s ×ˢ Set.univ) =
      torusPosition x ⁻¹' s := by
    ext p
    simp [affinePairHom, torusPosition]
  rw [eqSet] at h
  simpa only [AddCircle.measure_univ, ENNReal.ofReal_one, mul_one] using h

theorem torus_position_joint (x y : ℤ) (hxy : x ≠ y)
    {s t : Set UnitTorus} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    unitTorusPairVolume ((torusPosition x ⁻¹' s) ∩ (torusPosition y ⁻¹' t)) =
      (volume : Measure UnitTorus) s * volume t :=
  torus_affine_pair_prob x y hxy hs ht

end PSCC

open MeasureTheory Set
open scoped ENNReal

namespace PSCC

attribute [local instance] Real.fact_zero_lt_one

/-- An interval of width r based at a, in the quotient coordinates (a,a+1].
Used for a target cell and its translations on the unit torus. -/
def unitTorusArc (a r : ℝ) : Set UnitAddCircle :=
  (fun z => (AddCircle.measurableEquivIoc (1 : ℝ) a z : ℝ)) ⁻¹' Ioc a (a+r)

theorem unitTorusArc_measurable (a r : ℝ) : MeasurableSet (unitTorusArc a r) :=
  (measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) a).measurable)
    measurableSet_Ioc

theorem unitTorusArc_volume (a r : ℝ) (hr : r ≤ 1) :
    volume (unitTorusArc a r) = ENNReal.ofReal r := by
  let e := AddCircle.measurableEquivIoc (1 : ℝ) a
  let q := fun x : ℝ => (x : UnitAddCircle)
  have he : ∀ x : Ioc a (a+1), e (q x) = x := fun x => e.apply_symm_apply x
  have hp := (UnitAddCircle.measurePreserving_mk a).measure_preimage
    (unitTorusArc_measurable a r).nullMeasurableSet
  change (volume.restrict (Ioc a (a+1))) (q ⁻¹' unitTorusArc a r) =
    volume (unitTorusArc a r) at hp
  have hm : MeasurableSet (q ⁻¹' unitTorusArc a r) :=
    AddCircle.measurable_mk' (unitTorusArc_measurable a r)
  have hint : q ⁻¹' unitTorusArc a r ∩ Ioc a (a+1) = Ioc a (a+r) := by
    ext x
    constructor
    · rintro ⟨hx,hfund⟩
      change ((e (q x)) : ℝ) ∈ Ioc a (a+r) at hx
      rw [he ⟨x,hfund⟩] at hx
      exact hx
    · intro hx
      have hfund : x ∈ Ioc a (a+1) := ⟨hx.1, hx.2.trans (add_le_add_left hr a)⟩
      refine ⟨?_,hfund⟩
      change ((e (q x)) : ℝ) ∈ Ioc a (a+r)
      rw [he ⟨x,hfund⟩]
      exact hx
  rw [Measure.restrict_apply hm, hint, Real.volume_Ioc] at hp
  rw [add_sub_cancel_left] at hp
  exact hp.symm

end PSCC

namespace PSCC
open MeasureTheory
open scoped ENNReal

/-- Joint acceptance probabilities for two centers in one fresh coordinate. -/
theorem torus_arc_joint_prob (x y : ℤ) (hxy : x ≠ y)
    (a b r s : ℝ) (hr : r ≤ 1) (hs : s ≤ 1) :
    unitTorusPairVolume
      ((torusPosition x ⁻¹' unitTorusArc a r) ∩ (torusPosition y ⁻¹' unitTorusArc b s)) =
      ENNReal.ofReal r * ENNReal.ofReal s := by
  rw [torus_position_joint x y hxy (unitTorusArc_measurable a r) (unitTorusArc_measurable b s),
    unitTorusArc_volume a r hr, unitTorusArc_volume b s hs]

theorem torus_arc_marginal_prob (x : ℤ) (a r : ℝ) (hr : r ≤ 1) :
    unitTorusPairVolume (torusPosition x ⁻¹' unitTorusArc a r) = ENNReal.ofReal r := by
  rw [torus_position_marginal x (unitTorusArc_measurable a r), unitTorusArc_volume a r hr]

end PSCC
