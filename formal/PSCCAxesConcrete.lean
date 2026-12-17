import PSCCCoordinate
import PSCCAxes

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

universe u

/-- A history of independent axis draws, extended at the right. -/

def AxisHistory (Γ : Type u) : ℕ → Type u
  | 0 => PUnit
  | d+1 => AxisHistory Γ d × Γ

instance axisHistoryMeasurable {Γ : Type*} [MeasurableSpace Γ] :
    (d : ℕ) → MeasurableSpace (AxisHistory Γ d)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | d+1 => @Prod.instMeasurableSpace (AxisHistory Γ d) Γ (axisHistoryMeasurable d) ‹_›

noncomputable def axisLaw {Γ : Type*} [MeasurableSpace Γ] (ν : ℕ → Measure Γ) :
    (d : ℕ) → Measure (AxisHistory Γ d)
  | 0 => Measure.dirac PUnit.unit
  | d+1 => (axisLaw ν d).prod (ν d)

theorem axisLaw_probability {Γ : Type*} [MeasurableSpace Γ]
    (ν : ℕ → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)] (d : ℕ) :
    IsProbabilityMeasure (axisLaw ν d) := by
  induction d with
  | zero => change IsProbabilityMeasure (Measure.dirac PUnit.unit); infer_instance
  | succ d ih =>
    letI : IsProbabilityMeasure (axisLaw ν d) := ih
    change IsProbabilityMeasure ((axisLaw ν d).prod (ν d))
    infer_instance

noncomputable def axisCandidates {Γ : Type*} (X : Family)
    (test : ℕ → ℤ → Set Γ) : (d : ℕ) → AxisHistory Γ d → Family
  | 0, _ => X
  | d+1, z => by
    classical
    exact (axisCandidates X test d z.1).filter (fun x => z.2 ∈ test d x)

noncomputable def axisGood {Γ : Type*} (X : Family)
    (test : ℕ → ℤ → Set Γ) (a : ℕ → ℝ) : (d : ℕ) → Set (AxisHistory Γ d)
  | 0 => Set.univ
  | d+1 => {z | z.1 ∈ axisGood X test a d ∧
      a d*(axisCandidates X test d z.1).card ≤ (axisCandidates X test (d+1) z).card}

theorem axisCandidates_subset {Γ : Type*} (X : Family)
    (test : ℕ → ℤ → Set Γ) (d : ℕ) (z : AxisHistory Γ d) :
    axisCandidates X test d z ⊆ X := by
  classical
  induction d with
  | zero => exact Subset.rfl
  | succ d ih => exact (filter_subset _ _).trans (ih z.1)

theorem axisCandidates_mem_measurable {Γ : Type*} [MeasurableSpace Γ] (X : Family)
    (test : ℕ → ℤ → Set Γ) (ht : ∀ i x, MeasurableSet (test i x)) (d : ℕ) (x : ℤ) :
    MeasurableSet {z : AxisHistory Γ d | x ∈ axisCandidates X test d z} := by
  classical
  induction d with
  | zero => change MeasurableSet {z : PUnit | x ∈ X}; exact MeasurableSet.const _
  | succ d ih =>
    change MeasurableSet {z : AxisHistory Γ d × Γ | x ∈ axisCandidates X test (d+1) z}
    exact (show {z : AxisHistory Γ d × Γ | x ∈ axisCandidates X test (d+1) z} =
      Prod.fst ⁻¹' {a | x ∈ axisCandidates X test d a} ∩ Prod.snd ⁻¹' test d x by
      ext z; simp [axisCandidates])
      ▸ ((ih.preimage measurable_fst).inter ((ht d x).preimage measurable_snd))

theorem axisCandidates_card_measurable {Γ : Type*} [MeasurableSpace Γ] (X : Family)
    (test : ℕ → ℤ → Set Γ) (ht : ∀ i x, MeasurableSet (test i x)) (d : ℕ) :
    Measurable (fun z : AxisHistory Γ d => ((axisCandidates X test d z).card:ℝ)) := by
  classical
  have H (z : AxisHistory Γ d) : ((axisCandidates X test d z).card:ℝ) =
      ∑ x ∈ X, if x ∈ axisCandidates X test d z then (1:ℝ) else 0 := by
    have eq : X.filter (fun x => x ∈ axisCandidates X test d z) = axisCandidates X test d z :=
      by ext x; exact ⟨fun h => (mem_filter.mp h).2,fun hx => mem_filter.mpr ⟨axisCandidates_subset X test d z hx,hx⟩⟩
    rw [sum_boole,eq]
  rw [show (fun z : AxisHistory Γ d => ((axisCandidates X test d z).card:ℝ)) =
    (fun z => ∑ x ∈ X, if x ∈ axisCandidates X test d z then (1:ℝ) else 0) from funext H]
  apply Finset.measurable_sum
  intro x _
  convert (measurable_const : Measurable (fun _ : AxisHistory Γ d => (1:ℝ))).indicator
    (axisCandidates_mem_measurable X test ht d x) using 1
  funext z
  by_cases hx : x ∈ axisCandidates X test d z <;> simp [Set.indicator_apply,hx]

theorem axisGood_measurable {Γ : Type*} [MeasurableSpace Γ] (X : Family)
    (test : ℕ → ℤ → Set Γ) (ht : ∀ i x, MeasurableSet (test i x)) (a : ℕ → ℝ) (d : ℕ) :
    MeasurableSet (axisGood X test a d) := by
  induction d with
  | zero => exact MeasurableSet.univ
  | succ d ih =>
    change MeasurableSet ((Prod.fst ⁻¹' axisGood X test a d) ∩
      {z : AxisHistory Γ d × Γ | a d*(axisCandidates X test d z.1).card ≤
        (axisCandidates X test (d+1) z).card})
    have H := (axisCandidates_card_measurable X test ht d).comp
      (measurable_fst : Measurable (Prod.fst : AxisHistory Γ d × Γ → AxisHistory Γ d))
    exact (ih.preimage measurable_fst).inter
      (measurableSet_le (measurable_const.mul H) (axisCandidates_card_measurable X test ht (d+1)))

/-- The probability of failure in the actual successive-coordinate
    experiment, in terms of per-axis fresh conditional distributions. -/
theorem axisLaw_failure {Γ : Type*} [MeasurableSpace Γ] (X : Family)
    (test : ℕ → ℤ → Set Γ) (ht : ∀ i x, MeasurableSet (test i x)) (a : ℕ → ℝ)
    (ν : ℕ → Measure Γ) [∀ i, IsProbabilityMeasure (ν i)] (ε : ℕ → ℝ≥0∞) (D : ℕ)
    (step : ∀ i < D, ∀ h ∈ axisGood X test a i,
      ν i {p | ((axisCandidates X test (i+1) (h,p)).card:ℝ) <
        a i*(axisCandidates X test i h).card} ≤ ε i) :
    axisLaw ν D ((axisGood X test a D)ᶜ) ≤ ∑ j ∈ range D, ε j := by
  induction D with
  | zero => simp [axisGood]
  | succ D ih =>
    let μ := axisLaw ν D
    letI : IsProbabilityMeasure μ := axisLaw_probability ν D
    let G := axisGood X test a D
    let G' := axisGood X test a (D+1)
    let F : Set (AxisHistory Γ D × Γ) := (Prod.fst ⁻¹' G) \ G'
    have hG := axisGood_measurable X test ht a D
    have hG' := axisGood_measurable X test ht a (D+1)
    have hF : MeasurableSet F := (hG.preimage measurable_fst).diff hG'
    have hs : F ⊆ G ×ˢ Set.univ := fun z hz => ⟨hz.1,Set.mem_univ _⟩
    have hL : (μ.prod (ν D)) F ≤ ε D*μ G := by
      apply axes_product_failure_bound μ (ν D) G F (ε D) hG hF hs
      intro h hh
      have eq : Prod.mk h ⁻¹' F = {p | ((axisCandidates X test (D+1) (h,p)).card:ℝ) <
        a D*(axisCandidates X test D h).card} := by
        ext p
        change (h ∈ G ∧ ¬(h ∈ G ∧ a D*(axisCandidates X test D h).card ≤
          ((axisCandidates X test (D+1) (h,p)).card:ℝ))) ↔ _
        simp [hh,not_le]
      rw [eq]
      exact step D (Nat.lt_succ_self _) h hh
    have lift : (μ.prod (ν D)) (Prod.fst ⁻¹' Gᶜ) = μ Gᶜ := by
      have ee : Prod.fst ⁻¹' Gᶜ = Gᶜ ×ˢ (Set.univ : Set Γ) := by ext z; simp
      rw [ee,Measure.prod_prod,measure_univ,mul_one]
    have eq : G'ᶜ = Prod.fst ⁻¹' Gᶜ ∪ F := by
      ext z; by_cases h : z.1 ∈ G <;> simp [F,G,G',axisGood,h]
    have hp := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have hg1 : μ G ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq measure_univ
    have H := hL.trans (mul_le_mul_left' hg1 (ε D))
    rw [mul_one] at H
    have H' : (μ.prod (ν D)) G'ᶜ ≤ ∑ j ∈ range (D+1), ε j := by
      rw [eq,sum_range_succ]
      exact (measure_union_le _ _).trans (add_le_add (lift.trans_le (by simpa only [μ,G] using hp)) H)
    simpa only [μ,G',axisLaw] using H'

end PSCC

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

noncomputable def conditionedAxis (A : Set (UnitTorus × UnitTorus)) :
    Measure (UnitTorus × UnitTorus) :=
  (unitTorusPairVolume A)⁻¹ • unitTorusPairVolume.restrict A

theorem conditionedAxis_probability (A : Set (UnitTorus × UnitTorus))
    (p : ℝ) (hp : 0 < p) (hA : ENNReal.ofReal p ≤ unitTorusPairVolume A) :
    IsProbabilityMeasure (conditionedAxis A) := by
  constructor
  apply axes_normalized_restrict_univ
  · exact (ne_of_gt ((ENNReal.ofReal_pos.mpr hp).trans_le hA))
  · exact ne_top_of_le_ne_top (by rw [unitTorusPairVolume_univ]; simp)
      (measure_mono (Set.subset_univ _))

theorem axisCandidates_torus_count (X : Family) (v r : ℕ → ℝ)
    (d : ℕ) (h : AxisHistory (UnitTorus × UnitTorus) d) (p : UnitTorus × UnitTorus) :
    let I := axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) d h
    ((axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) (d+1) (h,p)).card:ℝ) =
      ∑ x ∈ I, arcIndicator x (v d) (r d) p := by
  classical
  intro I
  change ((I.filter (fun x => p ∈ acceptedInArc x (v d) (r d))).card:ℝ) = _
  unfold arcIndicator
  simp_rw [Set.indicator_apply]
  rw [sum_boole]

/-- Joint probability bound for the actual successively restricted
    candidate lists under independent conditioned torus coordinates. -/
theorem torus_candidate_axis_failure (X : Family)
    (v r p : ℕ → ℝ) (D : ℕ) (D0 : 0 < D)
    (A : ℕ → Set (UnitTorus × UnitTorus)) (q : ℝ) (q0 : 0 < q)
    (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1) (p0 : ∀ i, 0 < p i)
    (align : ∀ i, ENNReal.ofReal (p i) ≤ unitTorusPairVolume (A i))
    (minMean : ∀ i < D, ∀ h ∈ axisGood X (fun i x => acceptedInArc x (v i) (r i))
        (fun i => (1-1/(3*(D:ℝ)))*r i) i,
      q ≤ (axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) i h).card*r i) :
    axisLaw (fun i => conditionedAxis (A i)) D
        ((axisGood X (fun i x => acceptedInArc x (v i) (r i))
          (fun i => (1-1/(3*(D:ℝ)))*r i) D)ᶜ) ≤
      ∑ i ∈ range D, ENNReal.ofReal (9*(D:ℝ)^2/q/p i) := by
  let ν := fun i => conditionedAxis (A i)
  let a := fun i => (1-1/(3*(D:ℝ)))*r i
  let test := fun i x => acceptedInArc x (v i) (r i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => conditionedAxis_probability _ _ (p0 i) (align i)
  apply axisLaw_failure X test (fun i x => acceptedInArc_measurable x (v i) (r i)) a ν
  intro i hi h hh
  let I := axisCandidates X test i h
  let B := {z | ((axisCandidates X test (i+1) (h,z)).card:ℝ) < a i*I.card}
  have μ : q ≤ (I.card:ℝ)*r i := minMean i hi h hh
  have μ0 : 0 < (I.card:ℝ)*r i := q0.trans_le μ
  have inc : B ⊆ {z | (∑ x ∈ I, arcIndicator x (v i) (r i) z) ≤
      (1-1/(3*(D:ℝ)))*((I.card:ℝ)*r i)} := by
    intro z hz
    change (∑ x ∈ I, arcIndicator x (v i) (r i) z) ≤ _
    have eq := axisCandidates_torus_count X v r i h z
    change ((axisCandidates X test (i+1) (h,z)).card:ℝ) =
      ∑ x ∈ I, arcIndicator x (v i) (r i) z at eq
    rw [← eq]
    have hh : ((axisCandidates X test (i+1) (h,z)).card:ℝ) < a i*I.card := hz
    exact hh.le.trans_eq (by unfold a; ring)
  have raw : unitTorusPairVolume B ≤ ENNReal.ofReal (9*(D:ℝ)^2/q) :=
    (measure_mono inc).trans ((torus_coordinate_failure I (v i) (r i) D
      (r0 i) (r1 i) (Nat.cast_pos.mpr D0) μ0).trans
      (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) q0 μ)))
  change (ν i) B ≤ _
  refine (axes_normalized_restrict_bound unitTorusPairVolume (A i) B _ raw).trans ?_
  calc
    _ ≤ (ENNReal.ofReal (p i))⁻¹*ENNReal.ofReal (9*(D:ℝ)^2/q) :=
      mul_le_mul_right' (ENNReal.inv_le_inv' (align i)) _
    _ = _ := by
      rw [ENNReal.ofReal_div_of_pos (p0 i),ENNReal.div_eq_inv_mul]

end PSCC

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

theorem axisGood_card_lower {Γ : Type*} (X : Family) (test : ℕ → ℤ → Set Γ)
    (a : ℕ → ℝ) (an : ∀ i, 0 ≤ a i) (d : ℕ) {z : AxisHistory Γ d}
    (hz : z ∈ axisGood X test a d) :
    (X.card:ℝ)*(∏ j ∈ range d, a j) ≤ (axisCandidates X test d z).card := by
  induction d with
  | zero => simp [axisCandidates]
  | succ d ih =>
    change z.1 ∈ axisGood X test a d ∧ a d*(axisCandidates X test d z.1).card ≤
      ((axisCandidates X test (d+1) z).card:ℝ) at hz
    rw [prod_range_succ,← mul_assoc]
    calc
      _ = a d*((X.card:ℝ)*(∏ j ∈ range d, a j)) := mul_comm _ _
      _ ≤ a d*(axisCandidates X test d z.1).card := mul_le_mul_of_nonneg_left (ih hz.1) (an d)
      _ ≤ _ := hz.2

theorem axes_loss_half (D i : ℕ) (D0 : 0 < D) (hi : i ≤ D) :
    (1/2:ℝ) ≤ (1-1/(3*(D:ℝ)))^i := by
  have Dp : 0 < (D:ℝ) := Nat.cast_pos.mpr D0
  have De : 1 ≤ (D:ℝ) := by exact_mod_cast D0
  let c := 1/(3*(D:ℝ))
  have cp : 0 ≤ c := by unfold c; positivity
  have c1 : c ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [De])
  have he : c*(D:ℝ) = 1/3 := by unfold c; field_simp; ring
  have hh : c*(i:ℝ) ≤ 1/3 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) cp).trans_eq he
  have H := one_add_mul_le_pow (a := -c) (by linarith only [c1]) i
  exact (by nlinarith only [hh] : (1/2:ℝ) ≤ 1+(i:ℝ)*(-c)).trans
    (by simpa only [sub_eq_add_neg,c] using H)

theorem torus_candidate_good_size (X : Family) (v r : ℕ → ℝ)
    (r0 : ∀ i, 0 ≤ r i) (D i : ℕ) (hD : 0 < D) (hi : i ≤ D)
    {h : AxisHistory (UnitTorus × UnitTorus) i}
    (good : h ∈ axisGood X (fun j x => acceptedInArc x (v j) (r j))
      (fun j => (1-1/(3*(D:ℝ)))*r j) i) :
    (X.card:ℝ)*(∏ j ∈ range i, r j)/2 ≤
      (axisCandidates X (fun j x => acceptedInArc x (v j) (r j)) i h).card := by
  let f := (1:ℝ)-1/(3*(D:ℝ))
  have D1 : 1 ≤ (D:ℝ) := by exact_mod_cast hD
  have fp : 0 ≤ f := by
    unfold f
    apply sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have H := axisGood_card_lower X _ (fun j => f*r j) (fun j => mul_nonneg fp (r0 j)) i good
  rw [prod_mul_distrib,prod_const,card_range] at H
  have base : 0 ≤ (X.card:ℝ)*∏ j ∈ range i, r j := by
    exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun j _ => r0 j)
  calc
    _ = ((X.card:ℝ)*∏ j ∈ range i,r j)*(1/2) := by ring
    _ ≤ ((X.card:ℝ)*∏ j ∈ range i,r j)*f^i :=
      mul_le_mul_of_nonneg_left (axes_loss_half D i hD hi) base
    _ = (X.card:ℝ)*(f^i*∏ j ∈ range i,r j) := by ring
    _ ≤ _ := H

/-- All fresh conditional means on successful prefixes are bounded below
    by half the original candidate count times the full box volume. -/
theorem torus_candidate_prefix_mean (X : Family) (v r : ℕ → ℝ)
    (r0 : ∀ i, 0 ≤ r i) (r1 : ∀ i, r i ≤ 1) (D i : ℕ) (hi : i < D)
    {h : AxisHistory (UnitTorus × UnitTorus) i}
    (good : h ∈ axisGood X (fun j x => acceptedInArc x (v j) (r j))
      (fun j => (1-1/(3*(D:ℝ)))*r j) i) :
    (X.card:ℝ)*(∏ j ∈ range D, r j)/2 ≤
      ((axisCandidates X (fun j x => acceptedInArc x (v j) (r j)) i h).card:ℝ)*r i := by
  have hd : 0 < D := Nat.zero_lt_of_lt hi
  have H := torus_candidate_good_size X v r r0 D i hd hi.le good
  have pr : (∏ j ∈ range D, r j) ≤ ∏ j ∈ range (i+1), r j :=
    calc
      _ = (∏ j ∈ range D \ range (i+1), r j)*(∏ j ∈ range (i+1), r j) :=
        (prod_sdiff (range_mono hi)).symm
      _ ≤ _ := mul_le_of_le_one_left (prod_nonneg fun j _ => r0 j)
        (prod_le_one (fun j _ => r0 j) (fun j _ => r1 j))
  have hh := mul_le_mul_of_nonneg_left pr (Nat.cast_nonneg X.card)
  rw [prod_range_succ] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num)).trans ((by ring :
    (X.card:ℝ)*((∏ j ∈ range i,r j)*r i)/2 =
      ((X.card:ℝ)*(∏ j ∈ range i,r j)/2)*r i).le.trans
    (mul_le_mul_of_nonneg_right H (r0 i)))

end PSCC
