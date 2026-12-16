import PSCCCoordinate
import PSCCRepair
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

namespace PSCC
open Finset MeasureTheory

/-- A finite seed with a separate random choice for every possible
    candidate family, sampled independently of the torus coordinates. -/
abbrev RootSeed (X : Family) := ∀ U : ↥X.powerset, Option ↥U.val

noncomputable def rootChoice (X : Family) (seed : RootSeed X) (U : ↥X.powerset) :
    Option ℤ := (seed U).map Subtype.val

private noncomputable def rootMarginal (X : Family) (U : ↥X.powerset) (z : Option ↥U.val) : ℝ :=
  match z with
  | none => if U.val.Nonempty then 0 else 1
  | some _ => (U.val.card:ℝ)⁻¹

noncomputable def rootWeight (X : Family) (seed : RootSeed X) : ℝ :=
  ∏ U, rootMarginal X U (seed U)

theorem rootWeight_nonneg (X : Family) (seed : RootSeed X) : 0 ≤ rootWeight X seed := by
  apply prod_nonneg
  intro U _
  cases seed U <;> simp only [rootMarginal, inv_nonneg, Nat.cast_nonneg]
  split <;> norm_num

private theorem rootMarginal_sum (X : Family) (U : ↥X.powerset) :
    ∑ i, rootMarginal X U i = 1 := by
  rw [Fintype.sum_option]
  simp only [rootMarginal,sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
  by_cases H : U.val.Nonempty
  · have H0 : (U.val.card:ℝ) ≠ 0 := (Nat.cast_pos.mpr (card_pos.mpr H)).ne'
    rw [if_pos H,zero_add,mul_inv_cancel₀ H0]
  · have eq := not_nonempty_iff_eq_empty.mp H
    simp [H,eq]

theorem rootWeight_sum (X : Family) : ∑ seed, rootWeight X seed = 1 := by
  classical
  have H := (Fintype.prod_sum (rootMarginal X)).symm
  simpa only [rootWeight,rootMarginal_sum,prod_const_one] using H

/-- Exactly the chosen candidate's uniform law, despite a single finite
    seed being usable for every candidate family. -/
theorem rootWeight_choose_bad (X : Family) (U : ↥X.powerset) (bad : Family) :
    (∑ seed, rootWeight X seed*(if (rootChoice X seed U).any (· ∈ bad) then 1 else 0)) =
      ((U.val∩bad).card:ℝ)/U.val.card := by
  classical
  let f (z : Option ↥U.val) : ℝ := if (z.map Subtype.val).any (· ∈ bad) then 1 else 0
  let g (V : ↥X.powerset) (z : Option ↥V.val) : ℝ :=
    if h : V = U then f (h ▸ z) else 1
  have hpoint (seed : RootSeed X) :
      ∏ V, g V (seed V) = f (seed U) := by
    rw [prod_eq_single U]
    · simp [g]
    · intro V _ hV; simp [g,hV]
    · simp
  have H := (Fintype.prod_sum (fun V z => rootMarginal X V z*g V z)).symm
  simp_rw [prod_mul_distrib,hpoint] at H
  change (∑ seed : RootSeed X, rootWeight X seed*f (seed U)) = _ 
  unfold rootWeight
  rw [H,prod_eq_single U]
  · simp [g,rootMarginal,f,Option.any]
    have hmul (x : ↥U.val) : (if (x:ℤ) ∈ bad then (U.val.card:ℝ)⁻¹ else 0) =
        (U.val.card:ℝ)⁻¹*(if (x:ℤ) ∈ bad then 1 else 0) := by split <;> simp
    simp_rw [hmul]
    rw [← mul_sum]
    have eq : (∑ x ∈ U.val.attach, (if (x:ℤ) ∈ bad then (1:ℝ) else 0)) = ((U.val∩bad).card:ℝ) := by
      rw [sum_boole]
      congr 1
      exact card_bij (fun x _ => (x:ℤ))
        (fun x hx => mem_inter.mpr ⟨x.property,(mem_filter.mp hx).2⟩)
        (fun x _ y _ h => Subtype.ext h)
        (fun x hx => ⟨⟨x,(mem_inter.mp hx).1⟩,mem_filter.mpr ⟨mem_attach _ _,(mem_inter.mp hx).2⟩,rfl⟩)
    rw [eq,div_eq_mul_inv,mul_comm]
  · intro j _ hj
    simpa [g,hj] using rootMarginal_sum X j
  · simp

/-- Candidate families defined by finitely many measurable membership
    tests are measurable, including the empty-candidate case. -/
theorem rootCandidates_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Family) (P : Ω → ℤ → Prop) [∀ z x, Decidable (P z x)]
    (hP : ∀ x ∈ X, MeasurableSet {z | P z x}) :
    letI : MeasurableSpace ↥X.powerset := ⊤
    Measurable (fun z : Ω =>
      (⟨X.filter (P z), mem_powerset.mpr (filter_subset _ _)⟩ : ↥X.powerset)) := by
  classical
  letI : MeasurableSpace ↥X.powerset := ⊤
  apply measurable_to_countable'
  intro U
  have eq : {z : Ω | (⟨X.filter (P z), mem_powerset.mpr (filter_subset _ _)⟩ :
      ↥X.powerset) = U} = ⋂ x ∈ X, {z : Ω | P z x ↔ x ∈ U.val} := by
    ext z
    constructor
    · intro hz
      have hh := congrArg Subtype.val hz
      simp only [Set.mem_iInter,Set.mem_setOf_eq]
      intro x hx
      rw [← hh]
      simp [hx]
    · intro hz
      apply Subtype.ext
      simp only [Set.mem_iInter,Set.mem_setOf_eq] at hz
      ext x
      by_cases hx : x ∈ X
      · simpa only [mem_filter,true_and,hx] using hz x hx
      · have nh : x ∉ U.val := fun H => hx ((mem_powerset.mp U.property) H)
        simp [hx,nh]
  change MeasurableSet {z : Ω | (⟨X.filter (P z), mem_powerset.mpr (filter_subset _ _)⟩ :
      ↥X.powerset) = U}
  rw [eq]
  exact MeasurableSet.biInter X.countable_toSet (fun x hx => by
    by_cases h : x ∈ U.val
    · simpa [h] using hP x hx
    · convert (hP x hx).compl using 1
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff,h,iff_false])

end PSCC

namespace PSCC
open Finset MeasureTheory

/-- Selection against independent finite randomness is a measurable part
    of the joint candidate experiment, including the no-root outcome. -/
theorem rootChoice_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : Family) (P : Ω → ℤ → Prop) [∀ z x, Decidable (P z x)]
    (hP : ∀ x ∈ X, MeasurableSet {z | P z x}) :
    letI : MeasurableSpace (RootSeed X) := ⊤
    letI : MeasurableSpace (Option ℤ) := ⊤
    Measurable (fun z : Ω × RootSeed X =>
      rootChoice X z.2 ⟨X.filter (P z.1), mem_powerset.mpr (filter_subset _ _)⟩) := by
  letI : MeasurableSpace (RootSeed X) := ⊤
  letI : MeasurableSpace (Option ℤ) := ⊤
  letI : MeasurableSpace ↥X.powerset := ⊤
  letI : MeasurableSingletonClass (RootSeed X) := ⟨fun _ => trivial⟩
  letI : MeasurableSingletonClass ↥X.powerset := ⟨fun _ => trivial⟩
  have H := rootCandidates_measurable X P hP
  exact (measurable_of_countable (fun z : RootSeed X × ↥X.powerset => rootChoice X z.1 z.2)).comp
    (measurable_snd.prodMk (H.comp measurable_fst))

end PSCC
namespace PSCC
open Finset MeasureTheory

/-- Count a missing root as a failure, even if the bad set is empty. -/
noncomputable def rootMiss (X : Family) (seed : RootSeed X) (U : ↥X.powerset) (bad : Family) : ℝ :=
  if rootChoice X seed U = none ∨ (rootChoice X seed U).any (· ∈ bad) then 1 else 0

/-- Conditional miss bound for each realized candidate family. Under the
    count threshold use a trivial bound; otherwise divide bad mass by q. -/
theorem rootMiss_conditional_bound (X : Family) (U : ↥X.powerset) (bad : Family)
    (q : ℝ) (q0 : 0 < q) :
    (∑ seed, rootWeight X seed * rootMiss X seed U bad) ≤
      (if (U.val.card:ℝ) < q then 1 else 0)+((U.val∩bad).card:ℝ)/q := by
  classical
  by_cases h : (U.val.card:ℝ) < q
  · rw [if_pos h,← rootWeight_sum X]
    -- Only the leading occurrence of 1 in the right-hand side is expanded.
    have b : ∀ seed, rootMiss X seed U bad ≤ 1 := by intro seed; unfold rootMiss; split <;> norm_num
    have H := sum_le_sum (s:= (univ : Finset (RootSeed X)))
      (g:= fun seed => rootWeight X seed * 1)
      (fun seed _ => mul_le_mul_of_nonneg_left (b seed) (rootWeight_nonneg X seed))
    simp only [mul_one] at H
    exact H.trans (le_add_of_nonneg_right (by positivity))
  · have card0 : 0 < (U.val.card:ℝ) := q0.trans_le (le_of_not_gt h)
    have hU : U.val.Nonempty := card_pos.mp (Nat.cast_pos.mp card0)
    have vanish (seed : RootSeed X) (hh : seed U = none) : rootWeight X seed = 0 := by
      unfold rootWeight
      apply prod_eq_zero (mem_univ U)
      simp [hh,hU,rootMarginal]
    have eq (seed : RootSeed X) : rootWeight X seed * rootMiss X seed U bad =
        rootWeight X seed * (if (rootChoice X seed U).any (· ∈ bad) then 1 else 0) := by
      cases he : seed U with
      | none => rw [vanish seed he]; simp
      | some x => simp [rootMiss,rootChoice,he]
    simp_rw [eq]
    rw [rootWeight_choose_bad,if_neg h,zero_add]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) q0 (le_of_not_gt h)

end PSCC
