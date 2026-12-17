import PSCCAxesConcrete

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- On one fixed block, the count is small only if some conditioned
    coordinate step failed. The reference mass is the actual box volume. -/
theorem torus_candidate_count_failure (X : Family) (hX : X.Nonempty)
    (v r p : ℕ → ℝ) (D : ℕ) (D0 : 0 < D)
    (A : ℕ → Set (UnitTorus × UnitTorus))
    (r0 : ∀ i, 0 < r i) (r1 : ∀ i, r i ≤ 1) (p0 : ∀ i, 0 < p i)
    (align : ∀ i, ENNReal.ofReal (p i) ≤ unitTorusPairVolume (A i)) :
    let q := (X.card:ℝ)*(∏ j ∈ range D, r j)/2
    axisLaw (fun i => conditionedAxis (A i)) D
        {h | ((axisCandidates X (fun i x => acceptedInArc x (v i) (r i)) D h).card:ℝ) < q} ≤
      ∑ i ∈ range D, ENNReal.ofReal (9*(D:ℝ)^2/q/p i) := by
  intro q
  have q0 : 0 < q := by
    exact div_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hX))
      (prod_pos (fun j _ => r0 j))) (by norm_num)
  refine (measure_mono (t := (axisGood X (fun i x => acceptedInArc x (v i) (r i))
    (fun i => (1-1/(3*(D:ℝ)))*r i) D)ᶜ) ?_).trans ?_
  · intro h hh good
    exact (not_lt_of_ge (torus_candidate_good_size X v r (fun i => (r0 i).le) D D D0 le_rfl good)) hh
  · exact torus_candidate_axis_failure X v r p D D0 A q q0 (fun i => (r0 i).le) r1 p0 align
      (fun i hi h good => torus_candidate_prefix_mean X v r (fun j => (r0 j).le) r1 D i hi good)

end PSCC
