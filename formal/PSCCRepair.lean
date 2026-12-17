import PSCCPlacement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace PSCC
open Finset

def CoversSum (B : Family) (s : ℤ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x+y=s

noncomputable def uncovered (S B : Family) : Family := by
  classical
  exact S.filter fun s => ¬CoversSum B s

noncomputable def missIndicator (B : Family) (s : ℤ) : ℝ := by
  classical
  exact if CoversSum B s then 0 else 1

theorem coversSum_of_subset {B C : Family} {s : ℤ} (sub : B ⊆ C) :
    CoversSum B s → CoversSum C s := by
  rintro ⟨x,hx,y,hy,hs⟩
  exact ⟨x,sub hx,y,sub hy,hs⟩

/-- Add at most two points of A per missed target. -/
theorem repair_uncovered (A S B : Family) (sub : B ⊆ A)
    (reps : ∀ s ∈ S, CoversSum A s) :
    ∃ B' ⊆ A, B ⊆ B' ∧
      B'.card ≤ B.card + 2*(uncovered S B).card ∧
      ∀ s ∈ S, CoversSum B' s := by
  classical
  let U := uncovered S B
  have one (s : ℤ) : ∃ C ⊆ A, C.card ≤ 2 ∧ (s ∈ U → CoversSum C s) := by
    by_cases h : s ∈ U
    · have hS : s ∈ S := (mem_filter.mp h).1
      obtain ⟨a,ha,b,hb,hs⟩ := reps s hS
      exact ⟨{a,b},insert_subset ha (singleton_subset_iff.mpr hb),card_le_two,fun _ =>
        ⟨a,mem_insert_self _ _,b,mem_insert_of_mem (mem_singleton_self _),hs⟩⟩
    · exact ⟨∅,empty_subset _,by simp,fun hn => False.elim (h hn)⟩
  choose C hC cardC coverC using one
  let B' := B ∪ U.biUnion C
  have sub' : B' ⊆ A := by
    intro b hb
    rcases mem_union.mp hb with eq | hu
    · exact sub eq
    · obtain ⟨s,_,hs⟩ := mem_biUnion.mp hu
      exact hC s hs
  have Bsub : B ⊆ B' := fun _ h => mem_union_left _ h
  have small : (U.biUnion C).card ≤ 2*U.card := by
    calc
      _ ≤ ∑ s ∈ U, (C s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ U, 2 := sum_le_sum fun s _ => cardC s
      _ = _ := by simp [mul_comm]
  refine ⟨B',sub',Bsub,(card_union_le _ _).trans (Nat.add_le_add_left small _),?_⟩
  intro s hs
  by_cases hit : CoversSum B s
  · exact coversSum_of_subset Bsub hit
  · have su : s ∈ U := mem_filter.mpr ⟨hs,hit⟩
    exact coversSum_of_subset (fun _ hx => mem_union_right _ (mem_biUnion.mpr ⟨s,su,hx⟩))
      (coverC s su)

/-- The expected number left uncovered is the sum of the individual
    failure probabilities. -/
theorem uncovered_expectation {Ω : Type*} (Z : Finset Ω) (w : Ω → ℝ)
    (S : Family) (B : Ω → Family) (ε : ℝ)
    (miss : ∀ s ∈ S, fExp Z w (fun z => missIndicator (B z) s) ≤ ε) :
    fExp Z w (fun z => ((uncovered S (B z)).card : ℝ)) ≤ S.card*ε := by
  classical
  have eq (z : Ω) : ((uncovered S (B z)).card : ℝ) =
      ∑ s ∈ S, missIndicator (B z) s := by
    unfold uncovered
    rw [← sum_boole]
    apply sum_congr rfl
    intro s _
    by_cases h : CoversSum (B z) s <;> simp [h,missIndicator]
  simp_rw [eq,fExp_sum]
  calc
    _ ≤ ∑ _s ∈ S, ε := sum_le_sum miss
    _ = _ := by simp

theorem weighted_cost_choose {Ω : Type*} (Z : Finset Ω) (w f : Ω → ℝ) (K : ℝ)
    (hw : ∀ z ∈ Z, 0 ≤ w z) (normed : ∑ z ∈ Z, w z = 1)
    (avg : fExp Z w f ≤ K) :
    ∃ z ∈ Z, f z ≤ K := by
  classical
  have hZ : Z.Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at normed
  obtain ⟨z,hz,hmin⟩ := exists_min_image Z f hZ
  refine ⟨z,hz,?_⟩
  have cost : fExp Z w (fun _ => f z) ≤ fExp Z w f :=
    sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hmin y hy) (hw y hy)
  rw [fExp_const _ _ _ normed] at cost
  exact cost.trans avg

/-- Expected cost and expected missed targets may be optimized together
    without assuming independence between cost and successful coverage. -/
theorem randomized_cover_with_repair {Ω : Type*} (Z : Finset Ω) (w : Ω → ℝ)
    (A S : Family) (B : Ω → Family) (K ε : ℝ)
    (hw : ∀ z ∈ Z, 0 ≤ w z) (normed : ∑ z ∈ Z, w z = 1)
    (sub : ∀ z ∈ Z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (avg : fExp Z w (fun z => ((B z).card : ℝ)) ≤ K)
    (miss : ∀ s ∈ S, fExp Z w (fun z => missIndicator (B z) s) ≤ ε) :
    ∃ B' ⊆ A, (B'.card : ℝ) ≤ K+2*S.card*ε ∧ ∀ s ∈ S, CoversSum B' s := by
  classical
  let cost := fun z => ((B z).card : ℝ) + 2*((uncovered S (B z)).card : ℝ)
  have hc : fExp Z w cost ≤ K+2*S.card*ε := by
    unfold cost
    rw [fExp_add,fExp_scale]
    nlinarith only [avg,uncovered_expectation Z w S B ε miss]
  obtain ⟨z,hz,hcost⟩ := weighted_cost_choose Z w cost _ hw normed hc
  obtain ⟨B',sub',_,size,covers⟩ := repair_uncovered A S (B z) (sub z hz) reps
  have sz : (B'.card : ℝ) ≤ cost z := by unfold cost; exact_mod_cast size
  exact ⟨B',sub',sz.trans hcost,covers⟩

end PSCC
namespace PSCC
open Finset

/-- Expectation of a product under independent finite draws factors. -/
theorem independent_product_expect {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (f : ι → Ω → ℝ) :
    fExp (univ : Finset (ι → Ω)) (fun a => ∏ i, w (a i))
      (fun a => ∏ i, f i (a i)) =
      ∏ i, fExp (univ : Finset Ω) w (f i) := by
  unfold fExp
  simp_rw [← prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : ι) (b : Ω) => w b*f i b)).symm

/-- A single coordinate retains its original expectation in a product law. -/
theorem independent_single_expect {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (w : Ω → ℝ) (f : Ω → ℝ) (i : ι) (normed : ∑ x, w x = 1) :
    fExp (univ : Finset (ι → Ω)) (fun a => ∏ j, w (a j)) (fun a => f (a i)) =
      fExp (univ : Finset Ω) w f := by
  classical
  let g (j : ι) (x : Ω) := if j=i then f x else 1
  have point (a : ι → Ω) : (∏ j, g j (a j)) = f (a i) := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hj
      simp [g,hj]
    · simp
  have h := independent_product_expect w g
  simp_rw [point] at h
  rw [h,prod_eq_single i]
  · simp [g]
  · intro j _ hj
    exact (by simpa [g,hj] using fExp_const (univ : Finset Ω) w 1 normed)
  · simp

/-- Repeat the one-run cover independently and repair anything missed.
    The probability of a target remaining uncovered is at most ε^m. -/
theorem repeat_cover_and_repair {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (A S : Family) (B : Ω → Family) (K ε : ℝ) (m : ℕ)
    (hw : ∀ z, 0 ≤ w z) (normed : ∑ z, w z = 1)
    (sub : ∀ z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (avg : fExp (univ : Finset Ω) w (fun z => ((B z).card : ℝ)) ≤ K)
    (miss : ∀ s ∈ S, fExp (univ : Finset Ω) w (fun z => missIndicator (B z) s) ≤ ε) :
    ∃ B' ⊆ A, (B'.card : ℝ) ≤ (m:ℝ)*K+2*S.card*ε^m ∧ ∀ s ∈ S, CoversSum B' s := by
  classical
  let W (a : Fin m → Ω) := ∏ i, w (a i)
  let C (a : Fin m → Ω) := (univ : Finset (Fin m)).biUnion fun i => B (a i)
  have w0 (a : Fin m → Ω) : 0 ≤ W a := prod_nonneg fun _ _ => hw _
  have Wsum : ∑ a, W a = 1 := by
    unfold W
    rw [← Fintype.prod_sum]
    simp [normed]
  have subC : ∀ a, C a ⊆ A := by
    intro a x h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact sub _ hi
  have budget : fExp (univ : Finset (Fin m → Ω)) W (fun a => ((C a).card : ℝ)) ≤
      (m:ℝ)*K := by
    calc
      _ ≤ fExp univ W (fun a => ∑ i : Fin m, ((B (a i)).card : ℝ)) := by
        unfold fExp
        apply sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (w0 a)
        change ((C a).card : ℝ) ≤ ∑ i : Fin m, ((B (a i)).card : ℝ)
        have h : (C a).card ≤ ∑ i : Fin m, (B (a i)).card := card_biUnion_le
        exact_mod_cast h
      _ = ∑ _i : Fin m, fExp (univ : Finset Ω) w (fun z => ((B z).card : ℝ)) := by
        rw [fExp_sum]
        exact sum_congr rfl fun i _ =>
          independent_single_expect w (fun z => ((B z).card : ℝ)) i normed
      _ ≤ ∑ _i : Fin m, K := sum_le_sum fun _ _ => avg
      _ = _ := by simp
  have perTarget (s : ℤ) (hs : s ∈ S) :
      fExp (univ : Finset (Fin m → Ω)) W (fun a => missIndicator (C a) s) ≤ ε^m := by
    have ind0 (a : Fin m → Ω) (i : Fin m) : 0 ≤ missIndicator (B (a i)) s := by
      unfold missIndicator
      split <;> norm_num
    have ind_le (a : Fin m → Ω) :
        missIndicator (C a) s ≤ ∏ i, missIndicator (B (a i)) s := by
      by_cases cover : CoversSum (C a) s
      · simp only [missIndicator,if_pos cover]
        exact prod_nonneg fun i _ => ind0 a i
      · have fail (i : Fin m) : ¬CoversSum (B (a i)) s := by
          intro h
          exact cover (coversSum_of_subset
            (fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩) h)
        simp [missIndicator,cover,fail]
    calc
      _ ≤ fExp univ W (fun a => ∏ i, missIndicator (B (a i)) s) := by
        unfold fExp
        exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ind_le a) (w0 a)
      _ = ∏ _i : Fin m, fExp (univ : Finset Ω) w (fun z => missIndicator (B z) s) :=
        independent_product_expect w (fun (_i : Fin m) z => missIndicator (B z) s)
      _ ≤ ∏ _i : Fin m, ε := by
        apply prod_le_prod
        · intro i _
          apply sum_nonneg
          intro z _
          exact mul_nonneg (hw z) (by change 0 ≤ (if CoversSum (B z) s then (0:ℝ) else 1); split <;> norm_num)
        · exact fun _ _ => miss s hs
      _ = _ := by simp
  exact randomized_cover_with_repair univ W A S C ((m:ℝ)*K) (ε^m)
    (fun z _ => w0 z) Wsum (fun z _ => subC z) reps budget perTarget

end PSCC
namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- Finite measurable output types let the repair lemma be applied to a
    continuous experiment via its pushforward law on the possible lists. -/
theorem repeat_measured_cover_and_repair {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A S : Family) (B : Ω → Family) (K ε : ℝ) (m : ℕ)
    (sub : ∀ z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (cost : (∫ z, ((B z).card : ℝ) ∂μ) ≤ K)
    (miss : ∀ s ∈ S, (∫ z, missIndicator (B z) s ∂μ) ≤ ε) :
    ∃ B' ⊆ A, (B'.card : ℝ) ≤ (m:ℝ)*K+2*S.card*ε^m ∧ ∀ s ∈ S, CoversSum B' s := by
  let w (z : Ω) := μ.real {z}
  have integralEq (f : Ω → ℝ) : fExp (univ : Finset Ω) w f = ∫ z, f z ∂μ := by
    unfold fExp w
    symm
    have bound : Integrable f μ := by
      refine (integrable_const (∑ z, ‖f z‖)).mono'
        (measurable_of_countable f).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun z =>
        single_le_sum (fun y _ => norm_nonneg (f y)) (mem_univ z)
    rw [integral_fintype f bound]
    rfl
  have normed : ∑ z, w z = 1 := by
    have H := integralEq (fun _ => 1)
    simpa [fExp,Measure.real] using H
  exact repeat_cover_and_repair w A S B K ε m (fun _ => ENNReal.toReal_nonneg)
    normed sub reps ((integralEq _).trans_le cost)
    (fun s hs => (integralEq _).trans_le (miss s hs))

end PSCC
namespace PSCC
open Finset MeasureTheory

/-- A measurable experiment may have infinitely many seeds. Only the finite
    law of its output lists is needed to repeat and repair it. -/
theorem repeat_pushforward_cover_and_repair {Ω Γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Γ] [MeasurableSingletonClass Γ] [Fintype Γ]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (chooseList : Ω → Γ) (hchoose : Measurable chooseList)
    (A S : Family) (B : Γ → Family) (K ε : ℝ) (m : ℕ)
    (sub : ∀ z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (cost : (∫ x, ((B (chooseList x)).card : ℝ) ∂μ) ≤ K)
    (miss : ∀ s ∈ S, (∫ x, missIndicator (B (chooseList x)) s ∂μ) ≤ ε) :
    ∃ B' ⊆ A, (B'.card : ℝ) ≤ (m:ℝ)*K+2*S.card*ε^m ∧ ∀ s ∈ S, CoversSum B' s := by
  letI : IsProbabilityMeasure (Measure.map chooseList μ) := isProbabilityMeasure_map hchoose.aemeasurable
  have intEq (f : Γ → ℝ) :
      (∫ z, f z ∂Measure.map chooseList μ) = ∫ x, f (chooseList x) ∂μ :=
    integral_map_of_stronglyMeasurable hchoose (measurable_of_countable f).stronglyMeasurable
  exact repeat_measured_cover_and_repair (Measure.map chooseList μ) A S B K ε m sub reps
    ((intEq _).trans_le cost) (fun s hs => (intEq _).trans_le (miss s hs))

end PSCC
namespace PSCC
open Finset

/-- Enough independent rounds leave at most the n⁻² failure probability
    per target, which makes the final repair negligible. -/
theorem repeat_cover_log_budget {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (A S : Family) (B : Ω → Family) (K Ktargets n gamma ε : ℝ) (m : ℕ)
    (hw : ∀ z, 0 ≤ w z) (normed : ∑ z, w z = 1)
    (sub : ∀ z, B z ⊆ A) (reps : ∀ s ∈ S, CoversSum A s)
    (avg : fExp (univ : Finset Ω) w (fun z => ((B z).card : ℝ)) ≤ K)
    (miss : ∀ s ∈ S, fExp (univ : Finset Ω) w (fun z => missIndicator (B z) s) ≤ ε)
    (hn : 1 ≤ n) (ε0 : 0 ≤ ε) (εmax : ε ≤ Real.exp (-gamma*Real.log n))
    (many : 2 ≤ (m:ℝ)*gamma) (targets : (S.card : ℝ) ≤ Ktargets*n) :
    ∃ B' ⊆ A, (B'.card : ℝ) ≤ (m:ℝ)*K+2*Ktargets/n ∧ ∀ s ∈ S, CoversSum B' s := by
  have hn' : 0 < n := zero_lt_one.trans_le hn
  have log0 : 0 ≤ Real.log n := Real.log_nonneg hn
  have small : ε^m ≤ 1/n^2 := by
    calc
      _ ≤ Real.exp (-gamma*Real.log n)^m := pow_le_pow_left₀ ε0 εmax m
      _ = Real.exp (-(m:ℝ)*gamma*Real.log n) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ Real.exp (-2*Real.log n) := by
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_le_mul_of_nonneg_right many log0]
      _ = _ := by
        rw [show (-2:ℝ)*Real.log n = -(2*Real.log n) by ring,Real.exp_neg,
          show (2:ℝ)*Real.log n = (2:ℕ)*Real.log n by norm_num,
          Real.exp_nat_mul, Real.exp_log hn',one_div]
  obtain ⟨B',hb,hsize,hcovers⟩ :=
    repeat_cover_and_repair w A S B K ε m hw normed sub reps avg miss
  refine ⟨B',hb,hsize.trans ?_,hcovers⟩
  apply add_le_add_left
  calc
    _ ≤ 2*(S.card:ℝ)*(1/n^2) := mul_le_mul_of_nonneg_left small (by positivity)
    _ ≤ 2*(Ktargets*n)*(1/n^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left targets (by norm_num)) (by positivity)
    _ = _ := by field_simp; ring

end PSCC
