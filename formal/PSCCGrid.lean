import PSCCWindows
import Mathlib.MeasureTheory.Function.Floor

namespace PSCC
open Finset MeasureTheory
open scoped BigOperators

attribute [local instance] Real.fact_zero_lt_one

noncomputable def torusRep (z : UnitAddCircle) : ℝ :=
  (AddCircle.measurableEquivIco (1:ℝ) 0 z : ℝ)

theorem torusRep_bounds (z : UnitAddCircle) : 0 ≤ torusRep z ∧ torusRep z < 1 := by
  simpa [torusRep] using (AddCircle.measurableEquivIco (1:ℝ) 0 z).property

theorem torusRep_cast (z : UnitAddCircle) : (torusRep z : UnitAddCircle) = z :=
  (AddCircle.measurableEquivIco (1:ℝ) 0).symm_apply_apply z

theorem torusRep_measurable : Measurable torusRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable

noncomputable def torusCell (m : ℕ) (z : UnitAddCircle) : ℕ := ⌊(m:ℝ)*torusRep z⌋₊

theorem torusCell_measurable (m : ℕ) : Measurable (torusCell m) :=
  (measurable_const.mul torusRep_measurable).nat_floor

theorem torusCell_lt (m : ℕ) (hm : 0 < m) (z : UnitAddCircle) : torusCell m z < m := by
  exact Nat.floor_lt (mul_nonneg (Nat.cast_nonneg m) (torusRep_bounds z).1) |>.mpr
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left (torusRep_bounds z).2 (Nat.cast_pos.mpr hm))

theorem torusCell_interval (m : ℕ) (hm : 0 < m) (z : UnitAddCircle) :
    0 ≤ torusRep z - (torusCell m z:ℝ)/m ∧
      torusRep z - (torusCell m z:ℝ)/m < 1/m := by
  have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hz : 0 ≤ (m:ℝ)*torusRep z := mul_nonneg mp.le (torusRep_bounds z).1
  have low := Nat.floor_le hz
  have high := Nat.lt_floor_add_one ((m:ℝ)*torusRep z)
  refine ⟨sub_nonneg.mpr ((div_le_iff₀ mp).mpr (by simpa [torusCell,mul_comm] using low)),?_⟩
  apply (lt_div_iff₀ mp).mpr
  rw [sub_mul,div_mul_cancel₀ _ mp.ne']
  linarith only [high,show (↑(torusCell m z):ℝ)=↑⌊(m:ℝ)*torusRep z⌋₊ from rfl]

/-- Every remainder below 2^D has a dyadic expansion on the D low bits. -/
theorem dyadic_remainder_bits (D l : ℕ) (hl : l < 2^D) :
    ∃ bits : ℕ → Bool, l = ∑ h ∈ range D, if bits h then 2^h else 0 := by
  induction D generalizing l with
  | zero =>
    have : l = 0 := by simpa using hl
    exact ⟨fun _ => false,by simp [this]⟩
  | succ D ih =>
    by_cases h : l < 2^D
    · obtain ⟨bits,eq⟩ := ih l h
      let g (j : ℕ) := if j=D then false else bits j
      refine ⟨g,?_⟩
      rw [sum_range_succ]
      simp only [show g D = false by simp [g],Bool.false_eq_true,if_false,add_zero]
      rw [eq]
      exact sum_congr rfl fun j hj => by simp [g,ne_of_lt (mem_range.mp hj)]
    · have hp : l-2^D < 2^D := by
        rw [pow_succ] at hl
        omega
      obtain ⟨bits,eq⟩ := ih (l-2^D) hp
      let g (j : ℕ) := if j=D then true else bits j
      refine ⟨g,?_⟩
      rw [sum_range_succ]
      have he : ∑ j ∈ range D, (if g j then 2^j else 0) = l - 2^D := by
        rw [eq]
        exact sum_congr rfl fun j hj => by simp [g,ne_of_lt (mem_range.mp hj)]
      rw [he]
      simp only [g,if_pos rfl,ite_true]
      omega

/-- Block and low bits from the actual first-axis cell. The box error
    is in [0,w), not just an unsigned circular distance. -/
theorem torusCell_block_remainder (m D : ℕ) (hm : 0 < m) (z : UnitAddCircle) :
    ∃ (B : ℕ) (bits : ℕ → Bool) (x : ℝ), 0 ≤ x ∧ x < 1/m ∧
      B = torusCell m z / 2^D ∧
      z = (((B*2^D:ℕ):ℝ)/m + (∑ j ∈ range D, if bits j then (2:ℝ)^j/m else 0)+x : ℝ) := by
  let k := torusCell m z
  let x := torusRep z-(k:ℝ)/m
  obtain ⟨bits,he⟩ := dyadic_remainder_bits D (k % 2^D) (Nat.mod_lt _ (by positivity))
  obtain ⟨x0,x1⟩ := torusCell_interval m hm z
  refine ⟨k/2^D,bits,x,x0,x1,rfl,?_⟩
  have decomp : k/2^D*2^D + k%2^D = k := by rw [mul_comm,add_comm,Nat.mod_add_div]
  have decR : ((k/2^D*2^D:ℕ):ℝ)+((k%2^D:ℕ):ℝ)=k := by exact_mod_cast decomp
  have bitsR : (∑ j ∈ range D, if bits j then (2:ℝ)^j/m else 0) =
      ((k%2^D:ℕ):ℝ)/m := by
    rw [he,Nat.cast_sum,Finset.sum_div]
    exact sum_congr rfl fun j _ => by by_cases h : bits j = true <;> simp [h]
  rw [bitsR,← add_div,decR]
  convert (torusRep_cast z).symm using 2
  dsimp only [x]
  ring

/-- Exactly M/H blocks for H=2^D when every first-axis block is complete. -/
theorem blockGrid_card (d : ℕ) (i₀ : Fin d) (m : Fin d → ℕ) (H a : ℕ)
    (first : m i₀ = H*a) :
    H*Fintype.card (∀ i : Fin d, Fin (if i=i₀ then a else m i)) = ∏ i, m i := by
  classical
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← mul_prod_erase _ _ (mem_univ i₀),← mul_prod_erase _ _ (mem_univ i₀)]
  simp only [if_pos rfl,first]
  rw [mul_assoc]
  congr 1
  congr 1
  exact prod_congr rfl fun i hi => by simp [ne_of_mem_erase hi]

end PSCC
