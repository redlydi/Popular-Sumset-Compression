import PSCC

namespace PSCC

/-- The arithmetic part of the interval model: separation from integers of
every scaled true difference rules out false collisions after flooring. -/
theorem model_no_false_sums (α : ℝ) (M x y u v : ℤ)
    (sep : x + y ≠ u + v → ∀ k : ℤ, 2 ≤ |(M : ℝ) * (α * ((x : ℝ) + y - u - v) - k)|)
    (h : model α M x + model α M y = model α M u + model α M v) : x + y = u + v := by
  by_contra hn
  let a := (M : ℝ) * Int.fract (α * x)
  let b := (M : ℝ) * Int.fract (α * y)
  let c := (M : ℝ) * Int.fract (α * u)
  let d := (M : ℝ) * Int.fract (α * v)
  change ⌊a⌋ + ⌊b⌋ = ⌊c⌋ + ⌊d⌋ at h
  have h' : (⌊a⌋ : ℝ) + ⌊b⌋ = (⌊c⌋ : ℝ) + ⌊d⌋ := by exact_mod_cast h
  have hbound : |a + b - c - d| < 2 := by
    apply abs_lt.mpr
    constructor <;> linarith only [h', Int.floor_le a, Int.floor_le b, Int.floor_le c,
      Int.floor_le d, Int.lt_floor_add_one a, Int.lt_floor_add_one b,
      Int.lt_floor_add_one c, Int.lt_floor_add_one d]
  let k : ℤ := ⌊α * x⌋ + ⌊α * y⌋ - ⌊α * u⌋ - ⌊α * v⌋
  have he : a + b - c - d = (M : ℝ) * (α * ((x : ℝ) + y - u - v) - k) := by
    dsimp only [a, b, c, d, k, Int.fract]
    push_cast
    ring
  rw [he] at hbound
  exact (not_lt_of_ge (sep hn k)) hbound

theorem model_injOn_of_separation (A : Family) (α : ℝ) (M : ℤ)
    (sep : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x + y ≠ u + v →
      ∀ k : ℤ, 2 ≤ |(M : ℝ) * (α * ((x : ℝ) + y - u - v) - k)|) :
    Set.InjOn (model α M) ↑A := by
  intro x hx y hy h
  have hm := model_no_false_sums α M x x y x (sep x hx x hx y hy x hx)
    (congrArg (fun z : ℤ => z + model α M x) h)
  omega

/-- Pulling a subset back through an injective model costs exactly its size. -/
theorem model_pullback_card (A B : Family) (f : ℤ → ℤ)
    (hf : Set.InjOn f ↑A) (hb : B ⊆ A.image f) :
    (A.filter (fun x => f x ∈ B)).card = B.card := by
  let X := A.filter (fun x => f x ∈ B)
  have he : X.image f = B := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (hb hy)
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hy⟩, rfl⟩
  have hi : Set.InjOn f ↑X := by
    intro x hx y hy hxy
    exact hf (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy
  change X.card = B.card
  rw [← he, Finset.card_image_of_injOn hi]

theorem model_mem_range (α : ℝ) (M x : ℤ) (hM : 0 < M) :
    0 ≤ model α M x ∧ model α M x < M := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  change 0 ≤ ⌊(M : ℝ) * Int.fract (α * x)⌋ ∧ ⌊(M : ℝ) * Int.fract (α * x)⌋ < M
  refine ⟨Int.floor_nonneg.mpr (mul_nonneg hp.le (Int.fract_nonneg _)), Int.floor_lt.mpr ?_⟩
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (α * x)) hp

end PSCC
namespace PSCC
open Finset
open scoped BigOperators

/-- Finite union bound in witness form. -/
theorem exists_avoiding_finset_family {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (V : Finset α) (bad : ι → Finset α)
    (h : ∑ i ∈ I, (bad i).card < V.card) :
    ∃ v ∈ V, ∀ i ∈ I, v ∉ bad i := by
  classical
  by_contra! hnone
  have hs : V ⊆ I.biUnion bad := by
    intro v hv
    obtain ⟨i, hi, hvi⟩ := hnone v hv
    exact mem_biUnion.mpr ⟨i, hi, hvi⟩
  exact (not_lt_of_ge ((card_le_card hs).trans card_biUnion_le)) h

end PSCC

