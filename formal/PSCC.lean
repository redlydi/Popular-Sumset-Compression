import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Finset.Prod

import Mathlib.Tactic.Linarith

namespace PSCC

abbrev Family := Finset ℤ

def partners (A : Family) (s : ℤ) := A.filter fun x => s - x ∈ A

def Covers (A B : Family) (δ : ℝ) : Prop :=
  ∀ s : ℤ, δ * A.card ≤ ((partners A s).card : ℝ) →
    ∃ x ∈ B, ∃ y ∈ B, x + y = s

def FixedThreshold : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ K : ℝ, 0 < K ∧
    ∀ A : Family, A.Nonempty → ∃ B ⊆ A,
      (B.card : ℝ) ≤ K * Real.sqrt A.card ∧ Covers A B δ

def UniformBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ A : Family, A.Nonempty → ∃ B ⊆ A,
      (B.card : ℝ) ≤ C * (δ ^ 5)⁻¹ * Real.sqrt A.card ∧ Covers A B δ

theorem uniform_implies_fixed : UniformBound → FixedThreshold := by
  rintro ⟨C, hC, h⟩ δ hd h1
  exact ⟨_, mul_pos hC (inv_pos.mpr (pow_pos hd 5)), h δ hd h1⟩


open Finset

theorem ordered_count (A : Family) (s : ℤ) :
    (partners A s).card = ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card := by
  apply card_bij (fun x _ => (x, s - x))
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, by dsimp; omega⟩
  · intro x _ y _ h
    exact congrArg Prod.fst h
  · rintro ⟨x,y⟩ hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    change x + y = s at he
    have e : s - x = y := by omega
    exact ⟨x, mem_filter.mpr ⟨hx, e.symm ▸ hy⟩, Prod.ext rfl e⟩

noncomputable def reps (C A : Family) (s : ℤ) : ℝ :=
  ((C.filter fun x => s-x ∈ A).card : ℝ)

def placements (C Z : Family) (d : ℤ) :=
  Z.filter fun z => d + z ∈ C

-- Transport a set of first summands through the entire feasible fibre.
theorem transport (C A Z G : Family) (s z : ℤ) (r : ℝ)
    (hg : ∀ c ∈ G, s-c ∈ A ∧ r ≤ ((placements C Z (c-z)).card : ℝ)) :
    G.card * r ≤ ∑ v ∈ Z, reps C A (s-z+v) := by
  calc
    _ = ∑ _c ∈ G, r := by simp
    _ ≤ ∑ c ∈ G, ∑ v ∈ Z, if c-z+v ∈ C then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro c hc
      rw [sum_boole]
      exact (hg c hc).2
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro v _
      rw [sum_boole]
      unfold reps
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn (fun c => c-z+v) ?_ ?_
      · intro c hc
        obtain ⟨hc,hm⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨hm, by rw [show s-z+v-(c-z+v) = s-c by omega]; exact (hg c hc).1⟩
      · intro c _ d _ he
        dsimp at he
        omega

-- Extract the fraction of translates that are popular at a lower threshold.
theorem frequent (Z : Family) (f : ℤ → ℝ) (n t : ℝ) (hn : 0 < n)
    (ht : 0 ≤ t) (hf : ∀ v ∈ Z, f v ≤ n)
    (h : 2*t*n*Z.card ≤ ∑ v ∈ Z, f v) :
    t*Z.card ≤ ∑ v ∈ Z, if t*n ≤ f v then (1:ℝ) else 0 := by
  have h' : (∑ v ∈ Z, f v) ≤
      ∑ v ∈ Z, (t*n + n*(if t*n ≤ f v then (1:ℝ) else 0)) := by
    apply sum_le_sum
    intro v hv
    split
    · linarith [hf v hv, mul_nonneg ht hn.le]
    · linarith
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at h'
  apply le_of_mul_le_mul_left _ hn
  linarith

theorem failure_mass (C A Z Y : Family) (n t : ℝ) (hn : 0 < n)
    (ht : 0 ≤ t) (hc : (C.card : ℝ) ≤ n)
    (h : ∀ y ∈ Y, 2*t*n*Z.card ≤ ∑ v ∈ Z, reps C A (y+v)) :
    Y.card * (t*Z.card) ≤
      ∑ v ∈ Z, ∑ y ∈ Y, if t*n ≤ reps C A (y+v) then (1:ℝ) else 0 := by
  rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro y hy
  apply frequent Z (fun v => reps C A (y+v)) n t hn ht _ (h y hy)
  intro v _
  exact le_trans (Nat.cast_le.mpr (card_filter_le _ _)) hc


def diff (S X : Family) : Family := S.biUnion fun s => X.image fun x => s-x

def fails (A T : Family) (y : ℤ) := ∀ t ∈ T, y-t ∉ A

def merged (X : Family) (u : ℤ) := X.filter fun x => x+u ∈ X

theorem child {X : Family} {u x : ℤ} (h : x ∈ merged X u)
    {b : ℤ} (hb : b = 0 ∨ b = u) : x+b ∈ X := by
  obtain ⟨hl,hr⟩ := mem_filter.mp h
  rcases hb with rfl | rfl
  · simpa using hl
  · exact hr

def next (E : Family) (u : ℤ) := E ∪ E.image (fun y => y+u)

theorem next_bound (E : Family) (u : ℤ) : (next E u).card ≤ 2*E.card := by
  unfold next
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

def supplied (A B T : Family) (y : ℤ) :=
  fails A T y ∨ ∃ t ∈ T, y-t ∈ B

-- One partner for each successful difference, simultaneously for every center.
theorem choose_partners (A Y T : Family) :
    ∃ B ⊆ A, B.card ≤ Y.card ∧ ∀ y ∈ Y, supplied A B T y := by
  classical
  induction Y using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simp⟩
  | @insert y Y hy ih =>
    obtain ⟨B,hB,hc,h⟩ := ih
    rw [card_insert_of_not_mem hy]
    by_cases hf : fails A T y
    · refine ⟨B,hB,by omega,?_⟩
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact Or.inl hf
      · exact h z hz
    unfold fails at hf
    push_neg at hf
    obtain ⟨t,ht,ha⟩ := hf
    refine ⟨insert (y-t) B, insert_subset ha hB,
      (card_insert_le _ _).trans (Nat.add_le_add_right hc _), ?_⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact Or.inr ⟨t,ht,mem_insert_self _ _⟩
    rcases h z hz with hf | ⟨d,hd,hm⟩
    · exact Or.inl hf
    · exact Or.inr ⟨d,hd,mem_insert_of_mem hm⟩

-- Arbitrary finite path through the tree. Each failure moves to the parent.
theorem recover (A B : Family) (s : ℤ) (D : ℕ) (x : ℕ → ℤ)
    (T Y E : ℕ → Family) (u : ℕ → ℤ)
    (start : s-x 0 ∈ Y 0)
    (first : ∀ j ≤ D, ∀ t ∈ T j, x j+t ∈ B)
    (second : ∀ j ≤ D, s-x j ∈ Y j → supplied A B (T j) (s-x j))
    (bad : ∀ j < D, fails A (T j) (s-x j) → s-x j ∈ E j)
    (step : ∀ j < D, x j = x (j+1) ∨ x j = x (j+1)+u j)
    (lift : ∀ j < D, next (E j) (u j) ⊆ Y (j+1))
    (top : ¬ fails A (T D) (s-x D)) :
    ∃ a ∈ B, ∃ b ∈ B, a+b = s := by
  by_contra hn
  have miss (j : ℕ) (hj : j ≤ D) (hy : s-x j ∈ Y j) : fails A (T j) (s-x j) := by
    rcases second j hj hy with h | ⟨t,ht,hb⟩
    · exact h
    · exact False.elim (hn ⟨_,first j hj t ht,_,hb,by omega⟩)
  have path (j : ℕ) (hj : j ≤ D) : s-x j ∈ Y j := by
    induction j with
    | zero => exact start
    | succ j ih =>
      have he := bad j hj (miss j (by omega) (ih (by omega)))
      apply lift j hj
      rcases step j hj with h | h
      · exact mem_union_left _ (by rw [← h]; exact he)
      · exact mem_union_right _ (mem_image.mpr ⟨_,he,by omega⟩)
  exact top (miss D le_rfl (path D le_rfl))



end PSCC
