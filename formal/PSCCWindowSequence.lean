import PSCCSecondMean
import PSCCPlacement

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal Pointwise

noncomputable def paperPartnerWindows {G : Type*} [Add G]
    (V : Set G) (shift : ℕ → G) : ℕ → Set G
  | 0 => V
  | j+1 => nextWindow (paperPartnerWindows V shift j) (shift j)

theorem paperPartnerWindows_measurable {G : Type*} [AddGroup G]
    [MeasurableSpace G] [MeasurableAdd G] (V : Set G) (hV : MeasurableSet V) (shift : ℕ → G)
    (j : ℕ) : MeasurableSet (paperPartnerWindows V shift j) := by
  induction j with
  | zero => exact hV
  | succ j ih =>
    let W := paperPartnerWindows V shift j
    have eq : (fun x : G => x+shift j) '' W = (fun x => x+(-shift j)) ⁻¹' W := by
      ext z; constructor
      · rintro ⟨x,hx,rfl⟩
        simpa using hx
      · intro hz
        exact ⟨z+(-shift j),hz,neg_add_cancel_right z (shift j)⟩
    change MeasurableSet (W ∪ (fun x : G => x+shift j) '' W)
    rw [eq]
    exact ih.union (ih.preimage (measurable_id.add_const _))

def paperPartnerCandidates (S Q : Family) (E : ℕ → Family) (u : ℕ → ℤ) : ℕ → Family
  | 0 => diff S Q
  | j+1 => next (E j) (u j)

theorem paperPartnerCandidates_succ_card (S Q : Family) (E : ℕ → Family) (u : ℕ → ℤ) (j : ℕ) :
    (paperPartnerCandidates S Q E u (j+1)).card ≤ 2*(E j).card := by
  unfold paperPartnerCandidates next
  exact (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans_eq (by ring))

/-- The expected second-list bound for the actual recursively shifted
    windows and the paper's failure sets. -/
theorem paperPartner_mean_budget {G : Type*}
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] [MeasurableAdd₂ G]
    (ν : Measure G) [IsFiniteMeasure ν] [ν.IsAddLeftInvariant] [ν.IsAddRightInvariant]
    (ψ : ℤ →+ G) (A S Q : Family) (E T : ℕ → Family) (u : ℕ → ℤ) (D : ℕ)
    (V : Set G) (hV : MeasurableSet V) (n M K L : ℝ)
    (n0 : 0 ≤ n) (Mpos : 0 < M) (K0 : 0 ≤ K) (L0 : 0 ≤ L)
    (initial : ν V ≤ ENNReal.ofReal (L/M)) (targets : ((diff S Q).card:ℝ) ≤ K*n)
    (fail : ∀ j < D, ((E j).card:ℝ) ≤ n*Real.exp (-2*((j:ℝ)+1)))
    (meas : AEStronglyMeasurable (fun z =>
      ((sharedPartnerList ψ z A (paperPartnerCandidates S Q E u) T
        (paperPartnerWindows V (fun j => ψ (u j))) D).card:ℝ)) ν) :
    (∫ z, ((sharedPartnerList ψ z A (paperPartnerCandidates S Q E u) T
        (paperPartnerWindows V (fun j => ψ (u j))) D).card:ℝ) ∂ν) ≤
      L*n/M*(K+2/(1-2*Real.exp (-2))) := by
  let W := paperPartnerWindows V (fun j => ψ (u j))
  let Y := paperPartnerCandidates S Q E u
  let cost (j : ℕ) := ((Y j).card:ℝ)*ν.real (W j)
  have size (j : ℕ) : ν.real (W j) ≤ (2:ℝ)^j*(L/M) := by
    have h := (window_measure_growth ν W (fun j => ψ (u j)) (fun _ => rfl) j).trans
      (mul_le_mul_left' initial ((2:ℝ≥0∞)^j))
    have eq : (2:ℝ≥0∞)^j * ENNReal.ofReal (L/M) = ENNReal.ofReal ((2:ℝ)^j*(L/M)) := by
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [eq] at h
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  have start : cost 0 ≤ L*n/M*K := by
    have h := mul_le_mul targets (size 0) ENNReal.toReal_nonneg (by positivity : 0 ≤ K*n)
    change cost 0 ≤ K*n*((2:ℝ)^0*(L/M)) at h
    exact h.trans_eq (by ring)
  have rest (j : ℕ) (hj : j < D) : cost (j+1) ≤ L*n/M*2*((2:ℝ)*Real.exp (-2))^(j+1) := by
    have ysize : ((Y (j+1)).card:ℝ) ≤ 2 * (n*Real.exp (-2*((j:ℝ)+1))) := by
      exact (by exact_mod_cast paperPartnerCandidates_succ_card S Q E u j :
        ((Y (j+1)).card:ℝ) ≤ 2*(E j).card).trans (mul_le_mul_of_nonneg_left (fail j hj) (by norm_num))
    have h := mul_le_mul ysize (size (j+1)) ENNReal.toReal_nonneg (by positivity)
    refine h.trans_eq ?_
    rw [mul_pow,← Real.exp_nat_mul]
    push_cast
    ring
  have H := sharedPartnerList_mean_bound ν ψ A Y T W D
    (fun j _ => paperPartnerWindows_measurable V hV _ j) meas
  change _ ≤ ∑ j ∈ range (D+1), cost j at H
  rw [sum_range_succ'] at H
  exact H.trans ((by ring : (∑ j ∈ range D, cost (j+1))+cost 0 =
    cost 0+(∑ j ∈ range D, cost (j+1))).le.trans
    (shared_second_list_budget D n M K L n0 Mpos L0 cost start rest))

end PSCC
