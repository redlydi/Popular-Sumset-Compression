import PSCCBias
import PSCCRootMissIntegral

open Finset MeasureTheory
namespace PSCC
set_option maxHeartbeats 300000 in
open Classical in

/-- Root selection over the Haar-translated phase and the independent base law.
The bad-root comparison may depend on the base outcome, but not on the translating
phase. The bound preserves the exact joint incidence mass instead of a union bound. -/
theorem haar_joint_root_miss_bound {Ω G : Type*}
    [MeasurableSpace Ω] [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    (μ : Measure Ω) (ν : Measure G) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant]
    (X : Family) (base : ℤ → Ω → G) (V : ℤ → Set G) (E : ℤ → Set Ω)
    (hb : ∀ x ∈ X, Measurable (base x)) (hV : ∀ x ∈ X, MeasurableSet (V x))
    (hE : ∀ x ∈ X, MeasurableSet (E x))
    (q a b : ℝ) (q0 : 0 < q)
    (small : (μ.prod ν).real {p : Ω × G |
      ((X.filter (fun x => base x p.1 + p.2 ∈ V x)).card:ℝ) < q} ≤ a)
    (mass : ∑ x ∈ X, ν.real (V x) * μ.real (E x) ≤ b*q) :
    (∫ p : Ω × G, ∑ seed, rootWeight X seed * rootMiss X seed
      ⟨X.filter (fun x => base x p.1 + p.2 ∈ V x), mem_powerset.mpr (filter_subset _ _)⟩
      (X.filter (fun x => p.1 ∈ E x)) ∂(μ.prod ν)) ≤ a+b := by
  classical
  let ρ := μ.prod ν
  letI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let U (p : Ω × G) : ↥X.powerset :=
    ⟨X.filter (fun x => base x p.1 + p.2 ∈ V x), mem_powerset.mpr (filter_subset _ _)⟩
  let D (p : Ω × G) : ↥X.powerset :=
    ⟨X.filter (fun x => p.1 ∈ E x), mem_powerset.mpr (filter_subset _ _)⟩
  let F (p : ↥X.powerset × ↥X.powerset) : ℝ :=
    ∑ seed, rootWeight X seed * rootMiss X seed p.1 p.2.val
  letI : MeasurableSpace ↥X.powerset := ⊤
  letI : MeasurableSingletonClass ↥X.powerset := ⟨fun _ => trivial⟩
  have hp (x : ℤ) (hx : x ∈ X) :
      MeasurableSet {p : Ω × G | base x p.1 + p.2 ∈ V x} :=
    (hV x hx).preimage (((hb x hx).comp measurable_fst).add measurable_snd)
  have mU : Measurable U := rootCandidates_measurable X _ hp
  have mD : Measurable D :=
    rootCandidates_measurable X _ (fun x hx => (hE x hx).preimage measurable_fst)
  have iF : Integrable (fun p => F (U p,D p)) ρ := by
    have mF : Measurable F := measurable_of_countable F
    have meas : Measurable (fun p => F (U p,D p)) := mF.comp (mU.prodMk mD)
    refine Integrable.mono' (integrable_const (1:ℝ)) meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg]
    · calc
        F (U p,D p) ≤ ∑ seed, rootWeight X seed := by
          refine sum_le_sum fun seed _ => ?_
          unfold rootMiss
          split
          · simp
          · simpa using rootWeight_nonneg X seed
        _ = 1 := rootWeight_sum X
    · exact sum_nonneg fun seed _ => mul_nonneg (rootWeight_nonneg X seed)
        (by unfold rootMiss; split <;> norm_num)
  let C (x : ℤ) := {p : Ω × G | p.1 ∈ E x ∧ base x p.1 + p.2 ∈ V x}
  have mC (x : ℤ) (hx : x ∈ X) : MeasurableSet (C x) :=
    ((hE x hx).preimage measurable_fst).inter (hp x hx)
  let S (p : Ω × G) : ℝ := ((U p).val ∩ (D p).val).card
  have cEq (p : Ω × G) : S p = ∑ x ∈ X, (C x).indicator (fun _ => (1:ℝ)) p := by
    simp_rw [Set.indicator_apply]
    rw [sum_boole]
    apply congrArg (fun T : Family => (T.card : ℝ))
    ext x
    simp only [U,D,C,mem_inter,mem_filter,Set.mem_setOf_eq]
    exact ⟨fun ⟨⟨hx,hv⟩,_,he⟩ => ⟨hx,he,hv⟩, fun ⟨hx,he,hv⟩ => ⟨⟨hx,hv⟩,hx,he⟩⟩
  have cInt (x : ℤ) (hx : x ∈ X) :
      Integrable ((C x).indicator (fun _ => (1:ℝ))) ρ :=
    (integrable_const 1).indicator (mC x hx)
  have cFun : S = fun p => ∑ x ∈ X, (C x).indicator (fun _ => (1:ℝ)) p := funext cEq
  have iS : Integrable S ρ := by
    rw [cFun]
    exact integrable_finset_sum X cInt
  have mean : (∫ p, S p ∂ρ) = ∑ x ∈ X, ν.real (V x) * μ.real (E x) := by
    rw [cFun, integral_finset_sum X cInt]
    refine sum_congr rfl fun x hx => ?_
    rw [integral_indicator (mC x hx),setIntegral_const,smul_eq_mul,mul_one]
    unfold Measure.real
    rw [show ρ (C x) = ν (V x) * μ (E x) from
      haar_bias_block_independence μ ν (base x) (hb x hx) (E x) (V x) (hE x hx) (hV x hx)]
    exact ENNReal.toReal_mul
  let L : Set (Ω × G) := {p | ((U p).val.card:ℝ) < q}
  have mL : MeasurableSet L :=
    (show MeasurableSet {u : ↥X.powerset | (u.val.card:ℝ) < q} by trivial).preimage mU
  let l := L.indicator (fun _ => (1:ℝ))
  have iL : Integrable l ρ := (integrable_const 1).indicator mL
  have iSq : Integrable (fun p => S p/q) ρ := iS.div_const q
  have H := integral_mono iF (iL.add iSq) (fun p => by
    simpa [F,l,L,S,Set.indicator_apply] using
      rootMiss_conditional_bound X (U p) (D p).val q q0)
  change _ ≤ ∫ p, l p + S p/q ∂ρ at H
  rw [integral_add iL iSq,integral_div,mean] at H
  have low : (∫ p, l p ∂ρ) = ρ.real L := by
    rw [integral_indicator mL,setIntegral_const,smul_eq_mul,mul_one]
  rw [low] at H
  exact H.trans (add_le_add small ((div_le_iff₀ q0).mpr mass))

end PSCC

