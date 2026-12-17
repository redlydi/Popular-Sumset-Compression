import PSCCBohr
import Mathlib.Analysis.Normed.Group.AddCircle

namespace PSCC
open Finset
open scoped Pointwise

/-- Finite Bohr set for a list of additive phase maps. -/
noncomputable def phaseBohr {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) (r : ℝ) : Finset G := by
  classical
  exact univ.filter (fun x => ∀ i ∈ Γ, ‖phase i x‖ ≤ r)

theorem mem_phaseBohr {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) (r : ℝ) (x : G) :
    x ∈ phaseBohr Γ phase r ↔ ∀ i ∈ Γ, ‖phase i x‖ ≤ r := by
  classical
  simp [phaseBohr]

theorem phaseBohr_mono {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) {r s : ℝ} (h : r ≤ s) :
    phaseBohr Γ phase r ⊆ phaseBohr Γ phase s := by
  intro x hx
  exact (mem_phaseBohr Γ phase s x).mpr fun i hi =>
    ((mem_phaseBohr Γ phase r x).mp hx i hi).trans h

theorem phaseBohr_add {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) {r s : ℝ} {x y : G}
    (hx : x ∈ phaseBohr Γ phase r) (hy : y ∈ phaseBohr Γ phase s) :
    x+y ∈ phaseBohr Γ phase (r+s) := by
  apply (mem_phaseBohr Γ phase _ _).mpr
  intro i hi
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((mem_phaseBohr Γ phase r x).mp hx i hi) ((mem_phaseBohr Γ phase s y).mp hy i hi))

theorem phaseBohr_neg {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) {r : ℝ} {x : G}
    (hx : x ∈ phaseBohr Γ phase r) : -x ∈ phaseBohr Γ phase r := by
  apply (mem_phaseBohr Γ phase _ _).mpr
  intro i hi
  simpa only [map_neg,norm_neg] using (mem_phaseBohr Γ phase r x).mp hx i hi

theorem phaseBohr_zero {G I : Type*} [Fintype G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) {r : ℝ} (hr : 0 ≤ r) :
    0 ∈ phaseBohr Γ phase r := by
  apply (mem_phaseBohr Γ phase _ _).mpr
  intro i _
  simpa only [map_zero,norm_zero] using hr

/-- On a scale grid with sufficient total cardinality slack, find a
    radius with small relative growth, retaining translation control. -/
theorem phaseBohr_find_slow_growth {G I : Type*} [Fintype G] [DecidableEq G] [AddCommGroup G]
    (Γ : Finset I) (phase : I → G →+ UnitAddCircle) (r h e : ℝ)
    (h0 : 0 ≤ h) (e0 : 0 ≤ e) (j : ℕ) (hj : 0 < j)
    (budget : (Fintype.card G:ℝ) ≤
      ((phaseBohr Γ phase r).card:ℝ)*(1+e/2)^j) :
    ∃ i < j, let B := phaseBohr Γ phase (r+(i:ℝ)*h)
      let Q := phaseBohr Γ phase h
      ∀ y ∈ Q, let C := B.image (fun z => z+y)
        ((((B\C) ∪ (C\B)).card:ℕ):ℝ) ≤ e*B.card := by
  classical
  let seq := fun i : ℕ => phaseBohr Γ phase (r+(i:ℝ)*h)
  have last : ((seq j).card:ℝ) ≤ ((seq 0).card:ℝ)*(1+e/2)^j := by
    refine (Nat.cast_le.mpr (card_le_univ (seq j))).trans ?_
    simpa [seq] using budget
  obtain ⟨i,hi,slow⟩ := nested_card_ratio seq j (1+e/2) hj (by positivity) last
  refine ⟨i,hi,?_⟩
  intro B Q y hy C
  have Bsub : B ⊆ seq (i+1) := by
    apply phaseBohr_mono
    push_cast
    linarith
  have Csub : C ⊆ seq (i+1) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have H := phaseBohr_add Γ phase hx hy
    refine phaseBohr_mono Γ phase (s := r+((i+1:ℕ):ℝ)*h) ?_ H
    push_cast
    linarith
  have hb : B.card ≤ (seq (i+1)).card := card_le_card Bsub
  have hd := bohr_symmetric_difference B (seq (i+1)) y Bsub Csub
  have hd' : (((B\C) ∪ (C\B)).card:ℝ) ≤
      2*(((seq (i+1)).card:ℝ)-B.card) := by
    rw [← Nat.cast_sub hb]
    exact_mod_cast (show ((B\C) ∪ (C\B)).card ≤ 2*((seq (i+1)).card-B.card) from hd)
  exact hd'.trans (by change ((seq (i+1)).card:ℝ) ≤ (1+e/2)*B.card at slow; linarith only [slow])

end PSCC
namespace PSCC
open Finset

/-- A signed sum of distinct small phases magnifies the radius by at most
    the size of the generator set. -/
theorem signed_span_phase_norm {H G : Type*} [DecidableEq H] [AddCommGroup H]
    [NormedAddCommGroup G] (Γ T U : Finset H) (lift : H →+ G) (r : ℝ)
    (hr : 0 ≤ r) (sT : T ⊆ Γ) (sU : U ⊆ Γ) (disj : Disjoint T U)
    (small : ∀ i ∈ Γ, ‖lift i‖ ≤ r) :
    ‖lift ((∑ i ∈ T, i) - ∑ i ∈ U, i)‖ ≤ (Γ.card:ℝ)*r := by
  rw [map_sub,map_sum,map_sum]
  have helper (S : Finset H) (ss : S ⊆ Γ) :
      ‖∑ i ∈ S, lift i‖ ≤ (S.card:ℝ)*r := by
    calc
      _ ≤ ∑ i ∈ S, ‖lift i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, r := sum_le_sum fun i hi => small i (ss hi)
      _ = _ := by simp
  have hc : T.card+U.card ≤ Γ.card := by
    rw [← card_union_of_disjoint disj]
    exact card_le_card (union_subset sT sU)
  calc
    _ ≤ ‖∑ i ∈ T, lift i‖ + ‖∑ i ∈ U, lift i‖ := norm_sub_le _ _
    _ ≤ (T.card:ℝ)*r+(U.card:ℝ)*r := add_le_add (helper T sT) (helper U sU)
    _ = ((T.card:ℝ)+U.card)*r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hr

end PSCC
