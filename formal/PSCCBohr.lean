import PSCC
namespace PSCC
open Finset
open scoped Set

/-- A fixed number of ratios cannot all be large once the ambient
    cardinality controls the geometric growth. -/
theorem nested_card_ratio {ι : Type*} (B : ℕ → Finset ι) (D : ℕ) (g : ℝ)
    (hD : 0 < D) (g0 : 0 ≤ g)
    (bound : (B D).card ≤ ((B 0).card : ℝ)*g^D) :
    ∃ i < D, ((B (i+1)).card : ℝ) ≤ g*(B i).card := by
  by_contra! h
  have grow : ∀ j ≤ D, (0 < j → ((B 0).card : ℝ)*g^j < (B j).card) ∧
      ((B 0).card : ℝ)*g^j ≤ (B j).card := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have jD : j < D := by omega
      have prev := (ih jD.le).2
      have next := h j jD
      have hh : ((B 0).card : ℝ)*g^(j+1) < (B (j+1)).card := by
        calc
          _ = g*((B 0).card*g^j) := by rw [pow_succ]; ring
          _ ≤ g*(B j).card := mul_le_mul_of_nonneg_left prev g0
          _ < _ := next
      exact ⟨fun _ => hh,hh.le⟩
  exact (not_lt_of_ge bound) ((grow D le_rfl).1 hD)

/-- A finite collection and its translate pay at most twice the excess
    size of the containing enlarged Bohr set. -/
theorem bohr_symmetric_difference {G : Type*} [DecidableEq G] [AddGroup G]
    (B U : Finset G) (y : G)
    (h0 : B ⊆ U) (h1 : B.image (fun z => z+y) ⊆ U) :
    let C := B.image (fun z => z+y)
    ((B\C) ∪ (C\B)).card ≤ 2*(U.card-B.card) := by
  classical
  intro C
  have hC : C.card = B.card := card_image_of_injective B (fun _ _ h => add_right_cancel h)
  have both : (B∪C).card ≤ U.card := card_le_card (union_subset h0 h1)
  have unionEq := card_union_add_card_inter B C
  have l := card_sdiff_add_card_inter B C
  have r := card_sdiff_add_card_inter C B
  rw [inter_comm C B,hC] at r
  have rem : ((B\C) ∪ (C\B)).card ≤ (B\C).card+(C\B).card := card_union_le _ _
  omega

end PSCC
