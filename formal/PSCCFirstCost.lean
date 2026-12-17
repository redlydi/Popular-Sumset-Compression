import PSCCFirstList

namespace PSCC
open Finset

/-- Cost of the actual first list, counting the root only once per block. -/
theorem firstList_binary_budget {ι : Type*} (blocks : Finset ι) (root : ι → Option ℤ)
    (u : ℕ → ℤ) (T : ℕ → Family) (D : ℕ) (k P M : ℝ)
    (P0 : 0 ≤ P) (k0 : 0 ≤ k)
    (blockBudget : (blocks.card:ℝ)*(2:ℝ)^D ≤ M)
    (nonroot : ∀ j < D, ((T j).card:ℝ) ≤ P*((j:ℝ)+1))
    (top : ((T D).card:ℝ) ≤ k) :
    (((blocks.biUnion (fun b => blockFirstList u T (root b) D)).card):ℝ) ≤
      (k/(2:ℝ)^D+4*P)*M := by
  let H : ℝ := 2^D
  have H0 : 0 < H := by unfold H; positivity
  have H1 : 0 ≤ k/H+4*P := by positivity
  have size := firstList_card blocks root u T D
  have hs : (((blocks.biUnion (fun b => blockFirstList u T (root b) D)).card):ℝ) ≤
      (blocks.card:ℝ)*∑ j ∈ range (D+1), (2:ℝ)^(D-j)*((T j).card:ℝ) := by
    exact_mod_cast size
  have levels : (∑ j ∈ range (D+1), (2:ℝ)^(D-j)*((T j).card:ℝ)) ≤ k+4*P*H := by
    rw [sum_range_succ, Nat.sub_self,pow_zero,one_mul]
    have sm : (∑ j ∈ range D, (2:ℝ)^(D-j)*((T j).card:ℝ)) ≤ 4*P*H :=
      (sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (nonroot j (mem_range.mp hj))
        (by positivity)).trans (binary_budget D P P0)
    linarith only [sm,top]
  calc
    _ ≤ (blocks.card:ℝ)*(k+4*P*H) :=
      hs.trans (mul_le_mul_of_nonneg_left levels (Nat.cast_nonneg _))
    _ = (k/H+4*P)*((blocks.card:ℝ)*H) := by field_simp [H0.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left blockBudget H1

end PSCC
