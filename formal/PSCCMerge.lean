import PSCC
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin

namespace PSCC
open Finset
open scoped Pointwise

/-- Count a collision by the two elements of the translation set. -/
theorem merge_sum_eq_energy (X W : Family) :
    (∑ p ∈ W ×ˢ W, (merged X (p.1-p.2)).card) = addEnergy X W := by
  classical
  let E := (((X ×ˢ X) ×ˢ W ×ˢ W).filter fun p : (ℤ × ℤ) × ℤ × ℤ =>
    p.1.1 + p.2.1 = p.1.2 + p.2.2)
  have he (p : ℤ × ℤ) (hp : p ∈ W ×ˢ W) :
      (merged X (p.1-p.2)).card = (E.filter fun q => q.2 = p).card := by
    refine card_bij (fun x _ => ((x,x+(p.1-p.2)),p)) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h0,h1⟩ := mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨h0,h1⟩,hp⟩,?_⟩,rfl⟩
      dsimp
      omega
    · intro x _ y _ h
      exact congrArg (fun q : (ℤ × ℤ) × ℤ × ℤ => q.1.1) h
    · rintro ⟨⟨a,b⟩,w,w'⟩ hmem
      obtain ⟨hE,hp⟩ := mem_filter.mp hmem
      change (w,w') = p at hp
      subst p
      obtain ⟨ha,hb⟩ := mem_filter.mp hE
      obtain ⟨hpair,_⟩ := mem_product.mp ha
      obtain ⟨h0,h1⟩ := mem_product.mp hpair
      change a+w=b+w' at hb
      have h' : a+(w-w') = b := by omega
      exact ⟨a,mem_filter.mpr ⟨h0,h' ▸ h1⟩,by change ((a,a+(w-w')),w,w') = ((a,b),w,w'); rw [h']⟩
  calc
    _ = ∑ p ∈ W ×ˢ W, (E.filter fun q => q.2 = p).card := sum_congr rfl he
    _ = (E.filter fun q => q.2 ∈ W ×ˢ W).card :=
      sum_card_fiberwise_eq_card_filter E _ Prod.snd
    _ = E.card := by
      rw [filter_eq_self.mpr]
      intro q hq
      exact (mem_product.mp (mem_filter.mp hq).1).2
    _ = _ := rfl

/-- Cauchy--Schwarz lower bound for the aggregate merger overlap. -/
theorem merger_cauchy (X W : Family) :
    (X.card : ℝ)^2*(W.card : ℝ)^2 ≤
      ((X+W).card : ℝ) * ∑ p ∈ W ×ˢ W, ((merged X (p.1-p.2)).card : ℝ) := by
  have hh := le_card_add_mul_addEnergy X W
  rw [← merge_sum_eq_energy] at hh
  exact_mod_cast hh

end PSCC
namespace PSCC
open Finset

/-- Each level depends only on the high bits. -/
def treeCentre (u : ℕ → ℤ) (bits : ℕ → Bool) (x : ℤ) (D j : ℕ) : ℤ :=
  x + ∑ h ∈ Ico j D, if bits h then u h else 0

theorem treeCentre_root (u : ℕ → ℤ) (bits : ℕ → Bool) (x : ℤ) (D : ℕ) :
    treeCentre u bits x D D = x := by simp [treeCentre]

theorem treeCentre_step (u : ℕ → ℤ) (bits : ℕ → Bool) (x : ℤ)
    (D j : ℕ) (hj : j < D) :
    treeCentre u bits x D j = treeCentre u bits x D (j+1) ∨
      treeCentre u bits x D j = treeCentre u bits x D (j+1) + u j := by
  unfold treeCentre
  rw [sum_eq_sum_Ico_succ_bot hj]
  cases h : bits j
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h, add_comm, add_left_comm, add_assoc])

/-- A root builds admissible centres at every level using the common offsets. -/
theorem treeCentre_mem (X X' : ℕ → Family) (u : ℕ → ℤ) (bits : ℕ → Bool)
    (x : ℤ) (D : ℕ)
    (start : x ∈ X D)
    (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j)) :
    ∀ j ≤ D, treeCentre u bits x D j ∈ X j := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simpa [treeCentre_root] using start
  | of_succ j hj ih =>
    have hh := link j hj ih
    rcases treeCentre_step u bits x D j hj with h | h
    · rw [h]
      have hchild := child hh (b := 0) (Or.inl rfl)
      exact sub j hj (by simpa using hchild)
    · rw [h]
      exact sub j hj (child hh (b := u j) (Or.inr rfl))

theorem treeCentre_mem_pruned (X X' : ℕ → Family) (u : ℕ → ℤ) (bits : ℕ → Bool)
    (x : ℤ) (D j : ℕ) (hj : j < D)
    (start : x ∈ X D)
    (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j)) :
    treeCentre u bits x D j ∈ X' j := by
  have hh := link j hj (treeCentre_mem X X' u bits x D start sub link (j+1) hj)
  rcases treeCentre_step u bits x D j hj with h | h
  · rw [h]
    simpa using child hh (b := 0) (Or.inl rfl)
  · rw [h]
    exact child hh (b := u j) (Or.inr rfl)

def levelCentres (u : ℕ → ℤ) (x : ℤ) (D j : ℕ) : Family :=
  (univ : Finset (↥(Ico j D) → Bool)).image fun bits =>
    x+∑ h, if bits h then u h else 0

theorem levelCentres_card (u : ℕ → ℤ) (x : ℤ) (D j : ℕ) :
    (levelCentres u x D j).card ≤ 2^(D-j) := by
  unfold levelCentres
  refine card_image_le.trans_eq ?_
  simp [Fintype.card_fun, Nat.card_Ico]

theorem treeCentre_mem_levelCentres (u : ℕ → ℤ) (bits : ℕ → Bool)
    (x : ℤ) (D j : ℕ) :
    treeCentre u bits x D j ∈ levelCentres u x D j := by
  apply mem_image.mpr
  refine ⟨fun h => bits h, mem_univ _, ?_⟩
  exact congrArg (fun z : ℤ => x+z)
    (Finset.sum_coe_sort (Ico j D) (fun h => if bits h then u h else 0))

end PSCC
namespace PSCC
open Finset
open scoped BigOperators

theorem merger_forbidden_pair_count (W F : Family) :
    ((W ×ˢ W).filter fun p => p.1 - p.2 ∈ F).card ≤ W.card * F.card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1, p.1-p.2))
  · intro p hp
    obtain ⟨hp, hF⟩ := mem_filter.mp hp
    exact mem_product.mpr ⟨(mem_product.mp hp).1, hF⟩
  · intro p _ q _ h
    apply Prod.ext
    · have h1 := congrArg Prod.fst h
      exact h1
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      dsimp at h1 h2
      omega

theorem merger_nonforbidden_pair (W F : Family) (w : ℤ → ℝ) (C D : ℝ)
    (hC : 0 ≤ C) (hD : 0 < D)
    (bound : ∀ a ∈ W, ∀ b ∈ W, w (a-b) ≤ C)
    (total : D ≤ ∑ p ∈ W ×ˢ W, w (p.1-p.2))
    (budget : (W.card : ℝ) * (F.card : ℝ) * C ≤ D / 2) :
    ∃ a ∈ W, ∃ b ∈ W, a-b ∉ F ∧ D / (2 * (W.card : ℝ)^2) ≤ w (a-b) := by
  classical
  let V := W ×ˢ W
  let good := V.filter (fun p => p.1-p.2 ∉ F)
  let bad := V.filter (fun p => p.1-p.2 ∈ F)
  let f := fun p : ℤ × ℤ => w (p.1-p.2)
  have hbad : ∑ p ∈ bad, f p ≤ D / 2 := by
    calc
      _ ≤ ∑ p ∈ bad, C := by
        apply sum_le_sum
        intro p hp
        obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
        exact bound p.1 ha p.2 hb
      _ = (bad.card : ℝ) * C := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ((W.card : ℝ) * (F.card : ℝ)) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact_mod_cast merger_forbidden_pair_count W F
      _ ≤ D / 2 := budget
  have split : (∑ p ∈ bad, f p) + (∑ p ∈ good, f p) = ∑ p ∈ V, f p :=
    sum_filter_add_sum_filter_not V (fun p => p.1-p.2 ∈ F) f
  have hg : D / 2 ≤ ∑ p ∈ good, f p := by
    change D ≤ ∑ p ∈ V, f p at total
    linarith
  have hne : good.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hg
    linarith
  have hp : (0 : ℝ) < W.card := by
    obtain ⟨p,hp⟩ := hne
    exact_mod_cast card_pos.mpr ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1⟩
  let K := D / (2 * (W.card : ℝ)^2)
  have hK : 0 ≤ K := div_nonneg hD.le (by positivity)
  have hsize : (good.card : ℝ) ≤ (W.card : ℝ)^2 := by
    have hh := card_filter_le V (fun p => p.1-p.2 ∉ F)
    simpa [V, good, pow_two] using (show (good.card : ℝ) ≤ V.card by exact_mod_cast hh)
  have hsum : ∃ p ∈ good, K ≤ f p := by
    by_contra! h
    have hlt : ∑ p ∈ good, f p < ∑ _p ∈ good, K := sum_lt_sum_of_nonempty hne h
    rw [sum_const,nsmul_eq_mul] at hlt
    have he : (W.card : ℝ)^2 * K = D / 2 := by
      dsimp [K]
      field_simp [ne_of_gt hp]
      ring
    exact (not_lt_of_ge hg) (hlt.trans_le ((mul_le_mul_of_nonneg_right hsize hK).trans_eq he))
  obtain ⟨p,hp,hk⟩ := hsum
  obtain ⟨hw,hf⟩ := mem_filter.mp hp
  exact ⟨p.1,(mem_product.mp hw).1,p.2,(mem_product.mp hw).2,hf,hk⟩

end PSCC

namespace PSCC
open Finset
open scoped Pointwise

/-- Select a common merger offset outside a finite forbidden list. -/
theorem select_merger_offset (X W F : Family) (N : ℝ)
    (hx : X.Nonempty) (hw : W.Nonempty) (hN : 0 < N)
    (support : ((X+W).card : ℝ) ≤ 2*N)
    (budget : (W.card : ℝ)*(F.card : ℝ)*(X.card : ℝ) ≤
      ((X.card : ℝ)^2*(W.card : ℝ)^2/(2*N))/2) :
    ∃ u : ℤ, u ∉ F ∧ (X.card : ℝ)^2/(4*N) ≤ (merged X u).card := by
  let d := (X.card : ℝ)^2*(W.card : ℝ)^2/(2*N)
  have hnX : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have hnW : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  have dpos : 0 < d := by unfold d; positivity
  have sum_nonneg' : 0 ≤ ∑ p ∈ W ×ˢ W, ((merged X (p.1-p.2)).card : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have total : d ≤ ∑ p ∈ W ×ˢ W, ((merged X (p.1-p.2)).card : ℝ) := by
    unfold d
    apply (div_le_iff₀ (show 0 < 2*N by positivity)).mpr
    simpa only [mul_comm (2*N)] using
      (merger_cauchy X W).trans (mul_le_mul_of_nonneg_right support sum_nonneg')
  have mb (a b : ℤ) : ((merged X (a-b)).card : ℝ) ≤ X.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  obtain ⟨a, _, b, _, hF, hab⟩ := merger_nonforbidden_pair W F
    (fun u => ((merged X u).card : ℝ)) X.card d hnX.le dpos
    (fun a _ b _ => mb a b) total budget
  refine ⟨a-b, hF, ?_⟩
  have hEq : d/(2*(W.card : ℝ)^2) = (X.card : ℝ)^2/(4*N) := by
    unfold d
    field_simp; ring
  exact hEq ▸ hab

end PSCC
namespace PSCC
open Finset

/-- Each bounded coefficient vector with nonzero new coefficient can rule
    out at most one proposed offset. -/
theorem finite_forbidden_offsets (u : ℕ → ℤ) (j : ℕ) (R : ℤ) (hR : 0 ≤ R) :
    ∃ F : Family, F.card ≤ (2*R.toNat+1)^(j+1) ∧
      ∀ v ∉ F, ∀ a : Fin (j+1) → ℤ,
        (∀ i, -R ≤ a i ∧ a i ≤ R) →
        a (Fin.last j) ≠ 0 →
        (∑ i : Fin j, a i.castSucc*u i.val)+a (Fin.last j)*v ≠ 0 := by
  classical
  let I := Icc (-R) R
  let P := Fin (j+1) → ↥I
  let eqn (c : P) (v : ℤ) :=
    (∑ i : Fin j, (c i.castSucc).val*u i.val)+(c (Fin.last j)).val*v = 0
  let choose (c : P) : ℤ := if h : ∃ v, eqn c v then Classical.choose h else 0
  let F : Family := (univ : Finset P).image choose
  have nI : I.card = 2*R.toNat+1 := by
    dsimp [I]
    rw [Int.card_Icc]
    omega
  refine ⟨F, card_image_le.trans_eq ?_, ?_⟩
  · simp [P, Fintype.card_fun, nI]
  · intro v hv a ha hn he
    let c : P := fun i => ⟨a i,mem_Icc.mpr (ha i)⟩
    have hex : ∃ z, eqn c z := ⟨v,he⟩
    have hchosen : eqn c (choose c) := by
      unfold choose
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    change (∑ i : Fin j, a i.castSucc*u i.val)+a (Fin.last j)*(choose c) = 0 at hchosen
    have hmul : a (Fin.last j)*(choose c) = a (Fin.last j)*v := by linarith only [he,hchosen]
    have same : choose c = v := (mul_left_cancel₀ hn hmul)
    exact hv (mem_image.mpr ⟨c,mem_univ _,same⟩)

end PSCC
namespace PSCC
open Finset
open scoped Pointwise

/-- No nonzero relation with all coefficients between -R and R. -/
def shortIndependent {j : ℕ} (R : ℤ) (u : Fin j → ℤ) : Prop :=
  ∀ a : Fin j → ℤ, (∀ i, -R ≤ a i ∧ a i ≤ R) →
    (∑ i, a i*u i) = 0 → ∀ i, a i = 0

/-- Merger construction preserving the short-relation invariant of §2. -/
theorem merge_independent_step (X W : Family) (u : ℕ → ℤ) (j : ℕ) (R : ℤ)
    (hR : 0 ≤ R) (prior : shortIndependent R (fun i : Fin j => u i.val))
    (N : ℝ) (hx : X.Nonempty) (hw : W.Nonempty) (hN : 0 < N)
    (support : ((X+W).card : ℝ) ≤ 2*N)
    (budget : (W.card : ℝ)*((2*R.toNat+1:ℕ):ℝ)^(j+1)*(X.card : ℝ) ≤
      ((X.card : ℝ)^2*(W.card : ℝ)^2/(2*N))/2) :
    ∃ v : ℤ, (X.card : ℝ)^2/(4*N) ≤ (merged X v).card ∧
      shortIndependent R (Fin.lastCases v (fun i : Fin j => u i.val)) := by
  obtain ⟨F, hF, avoids⟩ := finite_forbidden_offsets u j R hR
  have hc : (F.card : ℝ) ≤ ((2*R.toNat+1:ℕ):ℝ)^(j+1) := by exact_mod_cast hF
  have hbudget := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) W.card))
    (Nat.cast_nonneg (α := ℝ) X.card)).trans budget
  obtain ⟨v, vn, overlap⟩ := select_merger_offset X W F N hx hw hN support hbudget
  refine ⟨v, overlap, ?_⟩
  intro a ha he
  rw [Fin.sum_univ_castSucc] at he
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last] at he
  have z : a (Fin.last j) = 0 := by
    by_contra hne
    exact avoids v vn a ha hne he
  have rest : ∀ i : Fin j, a i.castSucc = 0 := prior (fun i => a i.castSucc)
    (fun i => ha i.castSucc) (by simpa [z] using he)
  exact Fin.lastCases z rest

end PSCC
namespace PSCC
open Finset

/-- Exact first-list budget for a binary tree with pattern length linear
    in the level. It is at most four times the number of cells. -/
theorem binary_weighted_sum (D : ℕ) :
    (∑ j ∈ range D, (2:ℝ)^(D-j)*((j:ℝ)+1)) + 2*D + 4 = 4*(2:ℝ)^D := by
  induction D with
  | zero => norm_num
  | succ D ih =>
    have inner : (∑ j ∈ range D, (2:ℝ)^(D+1-j)*((j:ℝ)+1)) =
        2*∑ j ∈ range D, (2:ℝ)^(D-j)*((j:ℝ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have ex : D+1-j = (D-j)+1 := by have := mem_range.mp hj; omega
      rw [ex,pow_succ]
      ring
    rw [sum_range_succ, inner, Nat.cast_succ, pow_succ]
    have expEq : D+1-D = 1 := by omega
    rw [expEq,pow_one]
    linarith only [ih]

theorem binary_budget (D : ℕ) (p : ℝ) (hp : 0 ≤ p) :
    (∑ j ∈ range D, (2:ℝ)^(D-j)*(p*((j:ℝ)+1))) ≤ 4*p*(2:ℝ)^D := by
  have h := binary_weighted_sum D
  have nonnegD : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have small : (∑ j ∈ range D, (2:ℝ)^(D-j)*((j:ℝ)+1)) ≤ 4*(2:ℝ)^D := by linarith
  calc
    _ = p*∑ j ∈ range D, (2:ℝ)^(D-j)*((j:ℝ)+1) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ ≤ p*(4*(2:ℝ)^D) := mul_le_mul_of_nonneg_left small hp
    _ = _ := by ring

end PSCC
