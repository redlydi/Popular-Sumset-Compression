import PSCC
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Complex.Exponential
import PSCCAffine

namespace PSCC
open Finset

/-- At each step the old window is kept and one translate is added, so
    the same windows can be used by every block. -/
def nextWindow {G : Type*} [Add G] (V : Set G) (v : G) : Set G :=
  V ∪ (fun z => z+v) '' V

theorem nextWindow_mem {G : Type*} [Add G] {V : Set G} {v z : G} (h : z ∈ V) :
    z ∈ nextWindow V v ∧ z+v ∈ nextWindow V v := by
  exact ⟨Or.inl h, Or.inr ⟨z,h,rfl⟩⟩

theorem shifted_g_membership {G : Type*} [AddCommGroup G]
    (ψ : ℤ →+ G) (bias : G) (V : ℕ → Set G) (u : ℕ → ℤ)
    (s : ℤ) (x : ℕ → ℤ) (D : ℕ)
    (start : ψ (s-x 0)+bias ∈ V 0)
    (advance : ∀ j < D, nextWindow (V j) (ψ (u j)) ⊆ V (j+1))
    (step : ∀ j < D, x j = x (j+1) ∨ x j = x (j+1)+u j) :
    ∀ j ≤ D, ψ (s-x j)+bias ∈ V j := by
  intro j hj
  induction j with
  | zero => exact start
  | succ j ih =>
    have hj' : j < D := by omega
    obtain ⟨same,shifted⟩ := nextWindow_mem (v := ψ (u j)) (ih hj'.le)
    apply advance j hj'
    rcases step j hj' with eq | eq
    · simpa only [eq] using same
    · have h : s-x (j+1) = (s-x j)+u j := by omega
      rw [h,map_add]
      simpa only [add_assoc,add_left_comm,add_comm] using shifted

noncomputable def windowedDifferences {G : Type*} [Add G]
    (ψ : ℤ → G) (bias : G) (Y : Family) (V : Set G) : Family := by
  classical
  exact Y.filter (fun y => ψ y+bias ∈ V)

/-- Select one common second list, not one list per block. Its deterministic
    budget is the sum of the window-filtered difference counts. -/
theorem shared_window_cover {G : Type*} [AddCommGroup G]
    (ψ : ℤ →+ G) (bias : G) (A B₀ S : Family) (Y E T : ℕ → Family)
    (u : ℕ → ℤ) (V : ℕ → Set G) (D : ℕ) (x : ℤ → ℕ → ℤ)
    (first : ∀ s ∈ S, ∀ j ≤ D, ∀ t ∈ T j, x s j+t ∈ B₀)
    (yfirst : ∀ s ∈ S, s-x s 0 ∈ Y 0)
    (vfirst : ∀ s ∈ S, ψ (s-x s 0)+bias ∈ V 0)
    (advance : ∀ j < D, nextWindow (V j) (ψ (u j)) ⊆ V (j+1))
    (step : ∀ s ∈ S, ∀ j < D, x s j = x s (j+1) ∨ x s j = x s (j+1)+u j)
    (bad : ∀ s ∈ S, ∀ j < D, fails A (T j) (s-x s j) → s-x s j ∈ E j)
    (lift : ∀ j < D, next (E j) (u j) ⊆ Y (j+1))
    (top : ∀ s ∈ S, ¬fails A (T D) (s-x s D)) :
    let Yw (j : ℕ) := windowedDifferences ψ bias (Y j) (V j)
    ∃ B₁ ⊆ A, B₁.card ≤ ∑ j ∈ range (D+1), (Yw j).card ∧
      ∀ s ∈ S, ∃ a ∈ B₀, ∃ b ∈ B₁, a+b=s := by
  classical
  intro Yw
  have lists : ∀ j, ∃ B ⊆ A, B.card ≤ (Yw j).card ∧
      ∀ y ∈ Yw j, supplied A B (T j) y := fun j => choose_partners A (Yw j) (T j)
  choose C hC size supply using lists
  let B₁ := (range (D+1)).biUnion C
  have sub : B₁ ⊆ A := by
    intro b hb
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
    exact hC j hj
  have card : B₁.card ≤ ∑ j ∈ range (D+1), (Yw j).card :=
    card_biUnion_le.trans (sum_le_sum fun j _ => size j)
  refine ⟨B₁,sub,card,?_⟩
  intro s hs
  have windows := shifted_g_membership ψ bias V u s (x s) D
    (vfirst s hs) advance (step s hs)
  by_contra! no
  have fail (j : ℕ) (hj : j ≤ D) (hy : s-x s j ∈ Y j) : fails A (T j) (s-x s j) := by
    have yw : s-x s j ∈ Yw j := by
      unfold Yw windowedDifferences
      exact mem_filter.mpr ⟨hy,windows j hj⟩
    rcases supply j _ yw with h | ⟨t,ht,ht'⟩
    · exact h
    · have hm : s-x s j-t ∈ B₁ := mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),ht'⟩
      exact False.elim (no (x s j+t) (first s hs j hj t ht) (s-x s j-t) hm (by omega))
  have inY (j : ℕ) (hj : j ≤ D) : s-x s j ∈ Y j := by
    induction j with
    | zero => exact yfirst s hs
    | succ j ih =>
      have hj' : j < D := by omega
      have hb := bad s hs j hj' (fail j hj'.le (ih hj'.le))
      apply lift j hj'
      rcases step s hs j hj' with h | h
      · exact mem_union_left _ (by simpa only [h] using hb)
      · exact mem_union_right _ (mem_image.mpr ⟨_,hb,by omega⟩)
  exact top s hs (fail D le_rfl (inY D le_rfl))

end PSCC
namespace PSCC
open Finset

/-- Abstract quotient-coordinate form of the base window.  The common
    block origin and the intended dyadic displacement cancel exactly. -/
theorem placement_base_window {G : Type*} [AddCommGroup G]
    (π : ℝ →+ G) (origin : G) (placement root leaf : G)
    (w r q a b delta : ℝ) (D : ℕ) (err : ℕ → ℝ)
    (ha : a ∈ Set.Icc 0 r) (hb : b ∈ Set.Icc 0 w)
    (hphase : ∀ i < D, |err i| ≤ q) (hacc : (D:ℝ)*q ≤ r)
    (hroot : root = origin+π a)
    (hplace : placement = origin+π delta+π b)
    (hleaf : leaf = root+π (delta+∑ i ∈ range D, err i)) :
    placement-leaf ∈ π '' Set.Icc (-2*r) (w+2*r) := by
  have E : |∑ i ∈ range D, err i| ≤ r := by
    calc
      _ ≤ ∑ i ∈ range D, |err i| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ range D, q := sum_le_sum fun i hi => hphase i (mem_range.mp hi)
      _ = (D:ℝ)*q := by simp
      _ ≤ _ := hacc
  let z := b-a-∑ i ∈ range D, err i
  have hz : z ∈ Set.Icc (-2*r) (w+2*r) := by
    obtain ⟨hl,hu⟩ := abs_le.mp E
    exact ⟨by dsimp [z]; linarith [ha.1,ha.2,hb.1,hb.2],
      by dsimp [z]; linarith [ha.1,ha.2,hb.1,hb.2]⟩
  refine ⟨z,hz,?_⟩
  rw [hplace,hleaf,hroot]
  simp only [z,map_sub,map_add]
  abel

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- Uniform shift does not change window mass. Doubling a window at each
    level therefore costs at most 2^j in total. -/
theorem nextWindow_measure_le {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant] (V : Set G) (v : G) :
    μ (nextWindow V v) ≤ 2*μ V := by
  have he : (fun z : G => z+v) '' V = (fun z : G => z+(-v)) ⁻¹' V := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [Set.mem_preimage, add_neg_cancel_right] using hx
    · intro hz
      exact ⟨z+(-v),hz,neg_add_cancel_right z v⟩
  unfold nextWindow
  rw [he,two_mul]
  calc
    _ ≤ μ V + μ ((fun z : G => z+(-v)) ⁻¹' V) := measure_union_le _ _
    _ = _ := by rw [measure_preimage_add_right μ (-v) V]

theorem window_measure_growth {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] (μ : Measure G) [μ.IsAddRightInvariant]
    (V : ℕ → Set G) (shift : ℕ → G) (step : ∀ j, V (j+1) = nextWindow (V j) (shift j))
    (j : ℕ) :
    μ (V j) ≤ (2:ℝ≥0∞)^j*μ (V 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [step j,pow_succ']
    calc
      _ ≤ 2*μ (V j) := nextWindow_measure_le μ (V j) (shift j)
      _ ≤ 2*((2:ℝ≥0∞)^j*μ (V 0)) := mul_le_mul_left' ih _
      _ = _ := by rw [mul_assoc]

end PSCC
namespace PSCC
open Finset

/-- A small torus error has a real representative of the same magnitude. -/
theorem unitTorus_small_rep (z : UnitAddCircle) :
    ∃ e : ℝ, (e : UnitAddCircle) = z ∧ |e| = ‖z‖ := by
  obtain ⟨x⟩ := z
  change ∃ e : ℝ, (e : UnitAddCircle) = (x : UnitAddCircle) ∧ |e| = ‖(x : UnitAddCircle)‖
  refine ⟨x-(round x:ℤ),?_,?_⟩
  · rw [AddCircle.coe_sub]
    have hz : ((round x : ℝ) : UnitAddCircle) = 0 := by
      exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨round x, by simp [zsmul_eq_mul]⟩
    rw [hz,sub_zero]
  · rw [AddCircle.norm_eq]
    simp

noncomputable def unitTorusProjection : ℝ →+ UnitAddCircle where
  toFun x := x
  map_zero' := AddCircle.coe_zero _
  map_add' := AddCircle.coe_add _

/-- Actual base window for one coordinate of the torus. All discrepancies
    are measured modulo one; the sum of small real representatives supplies
    the real error fed to the common interval bound. -/
theorem torus_placement_base_window (origin root target leaf : UnitAddCircle)
    (w r q a b : ℝ) (D : ℕ) (ideal : ℕ → ℝ) (actual : ℕ → UnitAddCircle)
    (ha : a ∈ Set.Icc 0 r) (hb : b ∈ Set.Icc 0 w)
    (hphase : ∀ i < D, ‖actual i - (ideal i : UnitAddCircle)‖ ≤ q)
    (hacc : (D:ℝ)*q ≤ r)
    (hroot : root = origin+(a : UnitAddCircle))
    (hplace : target = origin+((∑ i ∈ range D, ideal i : ℝ) : UnitAddCircle)+(b : UnitAddCircle))
    (hleaf : leaf = root+∑ i ∈ range D, actual i) :
    target-leaf ∈ unitTorusProjection '' Set.Icc (-2*r) (w+2*r) := by
  choose err he hn using fun i => unitTorus_small_rep (actual i-(ideal i : UnitAddCircle))
  have hall (i : ℕ) : actual i = unitTorusProjection (ideal i+err i) := by
    change actual i = ((ideal i+err i : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_add,he]
    abel
  have hh : leaf = root+unitTorusProjection ((∑ i ∈ range D, ideal i)+(∑ i ∈ range D, err i)) := by
    rw [hleaf]
    simp_rw [hall]
    rw [← map_sum,sum_add_distrib]
  exact placement_base_window unitTorusProjection origin target root leaf w r q a b
    (∑ i ∈ range D, ideal i) D err ha hb (fun i hi => (hn i).trans_le (hphase i hi))
    hacc hroot hplace hh

end PSCC

namespace PSCC
open MeasureTheory Set
open scoped ENNReal
attribute [local instance] Real.fact_zero_lt_one
theorem unitTorusImageIcc_eq (a r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    (fun x : ℝ => (x : UnitAddCircle)) '' Icc a (a+r) =
      unitTorusArc a r ∪ {(a : UnitAddCircle)} := by
  let e := AddCircle.measurableEquivIoc (1 : ℝ) a
  let q := fun x : ℝ => (x : UnitAddCircle)
  change q '' Icc a (a+r) = _
  have he : ∀ x : Ioc a (a+1), e (q x) = x := fun x => e.apply_symm_apply x
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hx.1.eq_or_lt with h | h
    · exact Or.inr (show q x = q a by rw [h])
    · apply Or.inl
      have hfund : x ∈ Ioc a (a+1) := ⟨h, hx.2.trans (add_le_add_left hr a)⟩
      change ((e (q x)) : ℝ) ∈ Ioc a (a+r)
      rw [he ⟨x,hfund⟩]
      exact ⟨h,hx.2⟩
  · rintro (hz | hz)
    · change ((e z) : ℝ) ∈ Ioc a (a+r) at hz
      exact ⟨e z, ⟨hz.1.le,hz.2⟩, e.symm_apply_apply z⟩
    · exact ⟨a, ⟨le_rfl, le_add_of_nonneg_right hr₀⟩, hz.symm⟩

theorem unitTorusImageIcc_measurable (a r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    MeasurableSet ((fun x : ℝ => (x : UnitAddCircle)) '' Icc a (a+r)) := by
  rw [unitTorusImageIcc_eq a r hr₀ hr]
  exact (unitTorusArc_measurable a r).union (measurableSet_singleton _)

theorem unitTorusImageIcc_volume (a r : ℝ) (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    volume ((fun x : ℝ => (x : UnitAddCircle)) '' Icc a (a+r)) =
      ENNReal.ofReal r := by
  rw [unitTorusImageIcc_eq a r hr₀ hr, ← unitTorusArc_volume a r hr]
  have hzero : (volume : Measure UnitAddCircle) {(a : UnitAddCircle)} = 0 := by
    simpa using AddCircle.volume_closedBall (1 : ℝ) (x := (a : UnitAddCircle)) 0
  apply le_antisymm
  · exact (measure_union_le _ _).trans_eq (by rw [hzero, add_zero])
  · exact measure_mono subset_union_left

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable def torusBaseBox (d : ℕ) (w r : Fin d → ℝ) : Set (Fin d → UnitAddCircle) :=
  Set.pi Set.univ (fun i => (fun x : ℝ => (x : UnitAddCircle)) ''
    Set.Icc (-2*r i) (w i+2*r i))

theorem torusBaseBox_volume (d : ℕ) (w r : Fin d → ℝ)
    (bounds : ∀ i, 0 ≤ w i+4*r i ∧ w i+4*r i ≤ 1) :
    volume (torusBaseBox d w r) = ∏ i, ENNReal.ofReal (w i+4*r i) := by
  letI : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  unfold torusBaseBox
  rw [volume_pi_pi]
  apply prod_congr rfl
  intro i _
  have eq : w i+2*r i = -2*r i+(w i+4*r i) := by ring
  rw [eq, unitTorusImageIcc_volume _ _ (bounds i).1 (bounds i).2]

theorem torusBaseBox_volume_bound (d : ℕ) (hd : 0 < d) (w : Fin d → ℝ) (M : ℝ)
    (hM : 0 < M) (w0 : ∀ i, 0 ≤ w i)
    (prodw : (∏ i, w i) = 1/M)
    (w1 : ∀ i, w i+4*(w i/(100*(d:ℝ))) ≤ 1) :
    volume (torusBaseBox d w (fun i => w i/(100*(d:ℝ)))) ≤
      ENNReal.ofReal (Real.exp (1/25)/M) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  let g := 1+1/(25*(d:ℝ))
  have g0 : 0 ≤ g := by dsimp [g]; positivity
  have width0 (i : Fin d) : 0 ≤ w i+4*(w i/(100*(d:ℝ))) :=
    add_nonneg (w0 i) (mul_nonneg (by norm_num) (div_nonneg (w0 i) (by positivity)))
  rw [torusBaseBox_volume d w _ (fun i => ⟨width0 i,w1 i⟩)]
  have widen (i : Fin d) : w i+4*(w i/(100*(d:ℝ))) = g*w i := by
    unfold g
    ring
  simp_rw [widen, ENNReal.ofReal_mul g0]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod : (∏ i, ENNReal.ofReal (w i)) = ENNReal.ofReal (1/M) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => w0 i),prodw]
  rw [hprod, ← ENNReal.ofReal_pow g0, ← ENNReal.ofReal_mul (pow_nonneg g0 _)]
  apply ENNReal.ofReal_le_ofReal
  have gg : g ≤ Real.exp (1/(25*(d:ℝ))) := by
    simpa [g, add_comm] using Real.add_one_le_exp (1/(25*(d:ℝ)))
  have ge := pow_le_pow_left₀ g0 gg d
  rw [← Real.exp_nat_mul, show (d:ℝ)*(1/(25*(d:ℝ))) = 1/25 by field_simp; ring] at ge
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right ge (inv_nonneg.mpr hM.le)

end PSCC
