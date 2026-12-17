import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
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

-- Two successive overlaps give a common intermediate index.
theorem two_links {ι : Type} (I : ℤ → Set ι) (V : Set ℤ) (p s : ℤ)
    (hp : p ∈ V) (hs : s ∈ V) (shared : (I s ∩ I p).Nonempty)
    {i j : ι} (hi : i ∈ I s) (hj : j ∈ I p) :
    ∃ k, (∃ q ∈ V, i ∈ I q ∧ k ∈ I q) ∧ (∃ q ∈ V, k ∈ I q ∧ j ∈ I q) := by
  obtain ⟨k,hks,hkp⟩ := shared
  exact ⟨k,⟨s,hs,hi,hks⟩,⟨p,hp,hkp,hj⟩⟩

theorem endpoint_loss (A X : Family) (s : ℤ) :
    (partners A s).card ≤ (partners X s).card + 2 * (partners A s \ X).card := by
  let M := partners A s \ X
  have sub : partners A s ⊆ partners X s ∪ (M ∪ M.image (fun x => s-x)) := by
    intro x hx
    by_cases h : x ∈ X
    · by_cases g : s-x ∈ X
      · exact mem_union_left _ (mem_filter.mpr ⟨h,g⟩)
      have hm : s-x ∈ M := mem_sdiff.mpr ⟨mem_filter.mpr
        ⟨(mem_filter.mp hx).2, by rw [sub_sub_cancel]; exact (mem_filter.mp hx).1⟩,g⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hm,sub_sub_cancel _ _⟩))
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
  rw [two_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _))

def bucket (X : Family) (s : ℤ) (f : ℤ → ℤ) (b : ℤ) :=
  (partners X s).filter fun x => f x + f (s-x) = b

theorem bucket_le (X : Family) (s : ℤ) (f : ℤ → ℤ)
    (hf : Set.InjOn f ↑X) (b : ℤ) :
    (bucket X s f b).card ≤ (partners (X.image f) b).card := by
  refine card_le_card_of_injOn f ?_ ?_
  · intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    obtain ⟨ha,hc⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem f ha, mem_image.mpr ⟨_,hc,by omega⟩⟩
  · intro x hx y hy he
    exact hf (mem_filter.mp (mem_filter.mp hx).1).1 (mem_filter.mp (mem_filter.mp hy).1).1 he

theorem threshold_eighth (A X U : Family) (s : ℤ) (f : ℤ → ℤ) (δ : ℝ)
    (hA : A.Nonempty) (hd : 0 < δ) (hX : X ⊆ A) (hf : Set.InjOn f ↑X)
    (hs : δ * A.card ≤ ((partners A s).card : ℝ))
    (loss : ((partners A s \ X).card : ℝ) ≤ δ * A.card / 4)
    (hu : U.card ≤ 4)
    (hmap : ∀ x ∈ partners X s, f x + f (s-x) ∈ U) :
    ∃ b ∈ U, δ / 8 * (X.image f).card ≤ ((partners (X.image f) b).card : ℝ) := by
  have hcount : (partners X s).card ≤ ∑ b ∈ U, (partners (X.image f) b).card := by
    have sub : partners X s ⊆ U.biUnion (bucket X s f) := by
      intro x hx
      exact mem_biUnion.mpr ⟨_,hmap x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans
      (sum_le_sum fun b _ => bucket_le X s f hf b))
  have ep : ((partners A s).card : ℝ) ≤ (partners X s).card +
      2 * ((partners A s \ X).card : ℝ) := by exact_mod_cast endpoint_loss A X s
  have hx : δ * A.card / 2 ≤ ((partners X s).card : ℝ) := by linarith
  by_contra! h
  have hn : U.Nonempty := by
    by_contra! h0
    simp [Finset.not_nonempty_iff_eq_empty.mp h0] at hcount
    have he : A.card = 0 := by
      by_contra hg
      have ha : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg
      simp only [hcount,card_empty,Nat.cast_zero] at hx
      linarith [mul_pos hd ha]
    have := card_pos.mpr hA
    omega
  have hl : ((partners X s).card : ℝ) ≤
      ∑ b ∈ U, ((partners (X.image f) b).card : ℝ) := by exact_mod_cast hcount
  have ht := sum_lt_sum_of_nonempty hn h
  rw [sum_const,nsmul_eq_mul] at ht
  have h4 : (U.card : ℝ) ≤ 4 := by exact_mod_cast hu
  have ha : ((X.image f).card : ℝ) ≤ A.card :=
    Nat.cast_le.mpr (card_image_le.trans (card_le_card hX))
  have hmul := mul_le_mul_of_nonneg_right h4
    (mul_nonneg (show 0 ≤ δ/8 by linarith) (Nat.cast_nonneg (α := ℝ) (X.image f).card))
  linarith [mul_le_mul_of_nonneg_left ha hd.le]

theorem pullback (X U B : Family) (s : ℤ) (f : ℤ → ℤ)
    (hB : B ⊆ X.image f)
    (safe : ∀ x ∈ X, ∀ y ∈ X, f x + f y ∈ U → x+y = s)
    (hit : ∃ a ∈ B, ∃ b ∈ B, a+b ∈ U) :
    ∃ x ∈ X.filter (fun t => f t ∈ B), ∃ y ∈ X.filter (fun t => f t ∈ B), x+y = s := by
  obtain ⟨a,ha,b,hb,hs⟩ := hit
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (hB ha)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (hB hb)
  exact ⟨x,mem_filter.mpr ⟨hx,ha⟩,y,mem_filter.mpr ⟨hy,hb⟩,safe x hx y hy hs⟩

-- The two tests in Section 5 once their analytic error bounds are available.
theorem tested_localization (A C : Family) (s : ℤ) (δ smooth : ℝ)
    (hd : 0 < δ)
    (hs : δ * A.card ≤ reps A A s)
    (test1 : reps (A \ C) A s ≤ (δ/100 + δ/8) * A.card)
    (test2 : |reps A A s - smooth| ≤ δ/100 * A.card) :
    δ/2 * A.card ≤ reps C A s ∧ (δ-δ/100)*A.card ≤ smooth := by
  have split : reps A A s ≤ reps C A s + reps (A \ C) A s := by
    unfold reps
    rw [← Nat.cast_add]
    apply Nat.cast_le.mpr
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    obtain ⟨ha,hb⟩ := mem_filter.mp hx
    by_cases h : x ∈ C
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,h⟩,hb⟩)
  have := mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) A.card)
  constructor
  · linarith
  · linarith [(abs_le.mp test2).2]

theorem small_threshold_budget (δ L : ℝ) (hd : 0 < δ)
    (h : L * δ^9 ≤ 1) : L / δ ≤ ((δ^5)⁻¹)^2 := by
  rw [inv_pow, ← pow_mul, div_le_iff₀ hd]
  rw [← div_eq_inv_mul, le_div_iff₀ (pow_pos hd 10)]
  calc
    L * δ ^ (5 * 2) = L * δ^9 * δ := by ring
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right h hd.le
    _ = δ := one_mul _

noncomputable def model (α : ℝ) (M x : ℤ) := ⌊(M:ℝ) * Int.fract (α * x)⌋

theorem floor_pair (a b : ℝ) :
    ⌊a⌋ + ⌊b⌋ = ⌊a+b⌋ ∨ ⌊a⌋ + ⌊b⌋ = ⌊a+b⌋ - 1 := by
  have h : ((⌊a+b⌋:ℤ):ℝ) - 2 < (⌊a⌋:ℝ) + ⌊b⌋ := by
    linarith [Int.floor_le (a+b), Int.lt_floor_add_one a, Int.lt_floor_add_one b]
  have g : (⌊a⌋:ℝ) + ⌊b⌋ < (⌊a+b⌋:ℝ) + 1 := by
    linarith [Int.floor_le a, Int.floor_le b, Int.lt_floor_add_one (a+b)]
  have h' : ⌊a+b⌋ - 2 < ⌊a⌋ + ⌊b⌋ := by exact_mod_cast h
  have g' : ⌊a⌋ + ⌊b⌋ < ⌊a+b⌋ + 1 := by exact_mod_cast g
  omega

theorem four_images (α : ℝ) (M s : ℤ) :
    ∃ U : Family, U.card ≤ 4 ∧ ∀ x : ℤ,
      model α M x + model α M (s-x) ∈ U := by
  let v := model α M s
  refine ⟨{v,v-1,v+M,v+M-1}, ?_, ?_⟩
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
      (Nat.succ_le_succ card_le_two)))
  intro x
  let a := α * (x:ℝ)
  let b := α * ((s-x:ℤ):ℝ)
  have he : a+b = α*s := by unfold a b; push_cast; ring
  have hp := floor_pair ((M:ℝ)*Int.fract a) ((M:ℝ)*Int.fract b)
  rw [← mul_add] at hp
  have hv : ⌊(M:ℝ)*Int.fract (a+b)⌋ = v := by rw [he]; rfl
  change ⌊(M:ℝ)*Int.fract a⌋ + ⌊(M:ℝ)*Int.fract b⌋ ∈ _
  simp only [mem_insert, mem_singleton]
  rcases floor_pair a b with h | h
  · have hf : Int.fract a + Int.fract b = Int.fract (a+b) := by
      unfold Int.fract
      have hh := congrArg (fun z : ℤ => (z:ℝ)) h
      push_cast at hh
      linarith
    rw [hf,hv] at hp
    omega
  · have hf : Int.fract a + Int.fract b = Int.fract (a+b) + 1 := by
      unfold Int.fract
      have hh := congrArg (fun z : ℤ => (z:ℝ)) h
      push_cast at hh
      linarith
    rw [hf,mul_add,mul_one, Int.floor_add_intCast,hv] at hp
    omega

theorem model_transfer (A X : Family) (s M : ℤ) (δ α : ℝ)
    (hA : A.Nonempty) (hd : 0 < δ) (hX : X ⊆ A)
    (hf : Set.InjOn (model α M) ↑X)
    (hs : δ * A.card ≤ ((partners A s).card : ℝ))
    (loss : ((partners A s \ X).card : ℝ) ≤ δ * A.card / 4) :
    ∃ x ∈ partners X s, δ / 8 * (X.image (model α M)).card ≤
      ((partners (X.image (model α M)) (model α M x + model α M (s-x))).card : ℝ) := by
  obtain ⟨U,hU,h⟩ := four_images α M s
  let V := (partners X s).image fun x => model α M x + model α M (s-x)
  have sub : V ⊆ U := by
    intro b hb
    obtain ⟨x,_,rfl⟩ := mem_image.mp hb
    exact h x
  obtain ⟨b,hb,hp⟩ := threshold_eighth A X V s (model α M) δ hA hd hX hf hs loss
    ((card_le_card sub).trans hU) (fun x hx => mem_image.mpr ⟨x,hx,rfl⟩)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  exact ⟨x,hx,hp⟩

-- Symmetric exchange of incidence counts; the mass of thin fibres is small.
theorem prune_mass (C Z D : Family) (r : ℝ)
    (hd : ∀ c ∈ C, ∀ z ∈ Z, c-z ∈ D) :
    (∑ z ∈ Z, ∑ c ∈ C, if ((placements C Z (c-z)).card : ℝ) < r then (1:ℝ) else 0)
      ≤ D.card * max 0 r := by
  let L := D.filter (fun d => ((placements C Z d).card : ℝ) < r)
  calc
    _ ≤ ∑ z ∈ Z, ∑ d ∈ L, if d+z ∈ C then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro z hz
      rw [sum_boole, sum_boole]
      apply Nat.cast_le.mpr
      refine card_le_card_of_injOn (fun c => c-z) ?_ ?_
      · intro c hc
        obtain ⟨hc,hr⟩ := mem_filter.mp hc
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hd c hc z hz,hr⟩,by simpa⟩
      · intro c _ c' _ he
        dsimp at he
        omega
    _ ≤ _ := by
      rw [sum_comm]
      calc
        _ ≤ ∑ _d ∈ L, max 0 r := by
          apply sum_le_sum
          intro d hd'
          rw [sum_boole]
          exact le_trans (mem_filter.mp hd').2.le (le_max_right _ _)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (le_max_left _ _)

-- Exact weighted selection. Weight = feasible fibre size, cost = failed incidences.
theorem select_fibre {ι : Type} (P : Finset ι) (w cost : ι → ℝ)
    (m b : ℝ) (hc : ∀ i ∈ P, 0 ≤ cost i)
    (hm : 0 ≤ m) (hb : 0 ≤ b) (total : 0 < ∑ i ∈ P, w i)
    (small : P.card*m ≤ (∑ i ∈ P, w i)/4)
    (avg : (∑ i ∈ P, cost i) ≤ b*(∑ i ∈ P, w i)) :
    ∃ i ∈ P, m ≤ w i ∧ cost i ≤ 4*b*w i := by
  by_cases h : b = 0
  · have zero : ∀ i ∈ P, cost i ≤ 0 := by
      intro i hi
      have := (single_le_sum hc hi).trans avg
      simpa [h] using this
    by_contra! nope
    have hl : (∑ i ∈ P, w i) ≤ ∑ _i ∈ P, m := by
      apply sum_le_sum
      intro i hi
      by_contra! ht
      have := nope i hi ht.le
      rw [h] at this
      linarith [zero i hi]
    rw [sum_const,nsmul_eq_mul] at hl
    linarith
  have hp := lt_of_le_of_ne hb (Ne.symm h)
  by_contra! nope
  have hl : (∑ i ∈ P, 4*b*w i) ≤ ∑ i ∈ P, (4*b*m + cost i) := by
    apply sum_le_sum
    intro i hi
    rcases le_total m (w i) with hmi | him
    · exact (nope i hi hmi).le.trans (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hb) hm))
    · exact (mul_le_mul_of_nonneg_left him (by exact mul_nonneg (by norm_num) hb)).trans (le_add_of_nonneg_right (hc i hi))
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
  linarith [mul_le_mul_of_nonneg_left small hb,mul_pos hp total]

-- The conclusion of the pruned-fibre argument, retaining the original Z.
theorem bad_difference_bound (C A Z Y : Family) (n t r B : ℝ)
    (hn : 0 < n) (ht : 0 < t) (hz : Z.Nonempty) (hc : (C.card : ℝ) ≤ n)
    (good : ∀ y ∈ Y, ∃ s z : ℤ, ∃ G : Family, s-z = y ∧
      2*t*n*Z.card ≤ G.card*r ∧
      ∀ c ∈ G, s-c ∈ A ∧ r ≤ ((placements C Z (c-z)).card : ℝ))
    (inc : (∑ v ∈ Z, ∑ y ∈ Y, if t*n ≤ reps C A (y+v) then (1:ℝ) else 0) ≤ B*Z.card) :
    (Y.card : ℝ) ≤ B/t := by
  have h := failure_mass C A Z Y n t hn ht.le hc (by
    intro y hy
    obtain ⟨s,z,G,rfl,hg,hw⟩ := good y hy
    exact hg.trans (transport C A Z G s z r hw))
  apply (le_div_iff₀ ht).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Z.card by exact_mod_cast card_pos.mpr hz)
  rw [mul_assoc]
  exact h.trans inc

-- Pattern entries are indexed, so repeated offsets keep their multiplicity.
def fibre (C X D : Family) {k : ℕ} (T : Fin k → ↥D) : Family :=
  X.filter fun x => ∀ i, x + (T i).val ∈ C

def patternEquiv (C X D : Family) (k : ℕ)
    (hd : ∀ a ∈ C, ∀ x ∈ X, a-x ∈ D) :
    (↥X × (Fin k → ↥C)) ≃ (Σ T : Fin k → ↥D, ↥(fibre C X D T)) where
  toFun p := ⟨fun i => ⟨(p.2 i).val-p.1.val,hd _ (p.2 i).property _ p.1.property⟩,
    ⟨p.1.val,mem_filter.mpr ⟨p.1.property,fun i => by
      simp⟩⟩⟩
  invFun q := (⟨q.2.val,(mem_filter.mp q.2.property).1⟩,
    fun i => ⟨q.2.val+(q.1 i).val,(mem_filter.mp q.2.property).2 i⟩)
  left_inv p := by
    refine Prod.ext rfl (funext fun i => Subtype.ext ?_)
    dsimp
    omega
  right_inv q := by
    rcases q with ⟨T,⟨z,hz⟩⟩
    simp
    apply (Subtype.heq_iff_coe_eq _).mpr
    · rfl
    · intro w
      simp [fibre]

theorem fibre_total (C X D : Family) (k : ℕ)
    (hd : ∀ a ∈ C, ∀ x ∈ X, a-x ∈ D) :
    ∑ T : Fin k → ↥D, (fibre C X D T).card = X.card * C.card^k := by
  have h := Fintype.card_congr (patternEquiv C X D k hd)
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_sigma] at h
  simpa only [Fintype.card_fin,Fintype.card_coe] using h.symm

def missing (C A : Family) (s : ℤ) := C.filter fun a => s-a ∉ A

theorem bad_tuple_count (C A : Family) (s : ℤ) (k : ℕ) :
    (univ.filter (fun a : Fin k → ↥C => ∀ i, s-(a i).val ∉ A)).card =
    (missing C A s).card ^ k := by
  let e : {a : Fin k → ↥C // ∀ i, s-(a i).val ∉ A} ≃ (Fin k → ↥(missing C A s)) :=
    { toFun := fun a i => ⟨(a.val i).val,mem_filter.mpr ⟨(a.val i).property,a.property i⟩⟩
      invFun := fun b => ⟨fun i => ⟨(b i).val,(mem_filter.mp (b i).property).1⟩,
        fun i => (mem_filter.mp (b i).property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
  exact h

theorem posterior_count (C A X D : Family) (s : ℤ) (k : ℕ)
    (hd : ∀ a ∈ C, ∀ x ∈ X, a-x ∈ D) :
    (∑ T : Fin k → ↥D, ∑ z : ↥(fibre C X D T),
        if ∀ i, s-z.val-(T i).val ∉ A then 1 else 0) =
      X.card * (missing C A s).card ^ k := by
  let g := fun q : (Σ T : Fin k → ↥D, ↥(fibre C X D T)) =>
    if ∀ i, s-q.2.val-(q.1 i).val ∉ A then (1:ℕ) else 0
  have h := (patternEquiv C X D k hd).sum_comp g
  rw [Fintype.sum_sigma, Fintype.sum_prod_type] at h
  change (∑ T, ∑ z, g ⟨T,z⟩) = _
  rw [← h]
  have sub (x y : ℤ) : s-x-(y-x) = s-y := by omega
  simp only [g, patternEquiv, Equiv.coe_fn_mk, sub]
  rw [← bad_tuple_count C A s k, card_filter]
  simp

noncomputable def cost (C A X D F : Family) {k : ℕ} (T : Fin k → ↥D) : ℝ :=
  ∑ s ∈ F, ∑ z : ↥(fibre C X D T),
    if ∀ i, s-z.val-(T i).val ∉ A then (1:ℝ) else 0

theorem select_pattern (C A X D F : Family) (k : ℕ)
    (hd : ∀ a ∈ C, ∀ x ∈ X, a-x ∈ D)
    (hx : X.Nonempty) (hc : C.Nonempty)
    (m b : ℝ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hsize : (D.card:ℝ)^k * m ≤ X.card * (C.card:ℝ)^k / 4)
    (havg : (∑ s ∈ F, ((missing C A s).card:ℝ)^k) ≤ b * (C.card:ℝ)^k) :
    ∃ T : Fin k → ↥D, m ≤ ((fibre C X D T).card : ℝ) ∧
      cost C A X D F T ≤ 4*b*(fibre C X D T).card := by
  let w := fun T : Fin k → ↥D => ((fibre C X D T).card : ℝ)
  have hw : (∑ T, w T) = X.card * (C.card:ℝ)^k := by
    unfold w
    exact_mod_cast fibre_total C X D k hd
  have he : (∑ T : Fin k → ↥D, cost C A X D F T) =
      X.card * ∑ s ∈ F, ((missing C A s).card:ℝ)^k := by
    unfold cost
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro s _
    exact_mod_cast posterior_count C A X D s k hd
  have hpos : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hx
  have hcpos : (0:ℝ) < C.card := by exact_mod_cast card_pos.mpr hc
  obtain ⟨T,_,ht⟩ := select_fibre univ w (cost C A X D F) m b
    (by intro i _; unfold cost; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
    hm hb (by rw [hw]; exact mul_pos hpos (pow_pos hcpos _))
    (by simpa only [hw,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
                    Nat.cast_pow] using hsize)
    (by rw [he,hw,mul_left_comm b]; exact mul_le_mul_of_nonneg_left havg hpos.le)
  exact ⟨T,ht⟩

end PSCC
