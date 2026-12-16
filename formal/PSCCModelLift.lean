import PSCCSection5
import PSCCShortHaar

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- A short-interval asymptotic theorem can be made valid for every size
    without altering the threshold. On the finite initial range take A. -/
theorem short_interval_cover_all (b : ℕ) (δ : ℝ) (δ0 : 0 < δ)
    (h : ShortIntervalCover b δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Family) (m : ℕ), A.Nonempty →
      (m:ℝ) ≤ (A.card:ℝ)*(Real.log A.card)^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      ∃ V ⊆ A, (V.card:ℝ) ≤ K*Real.sqrt A.card ∧ Covers A V δ := by
  obtain ⟨K₀,hK,ev⟩ := h
  obtain ⟨n₀,he⟩ := eventually_atTop.mp ev
  let K := max K₀ (Real.sqrt (n₀:ℝ))
  have Kp : 0 < K := hK.trans_le (le_max_left _ _)
  refine ⟨K,Kp,?_⟩
  intro A m hA hm rangeA
  let P := (Icc (0:ℤ) (2*(m:ℤ))).filter (fun s => δ*A.card ≤ ((partners A s).card:ℝ))
  have hpl (s : ℤ) (hp : δ*A.card ≤ ((partners A s).card:ℝ)) : s ∈ P := by
    have H := (mul_pos δ0 (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le hp
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp H)
    have h₁ := rangeA x (mem_filter.mp hx).1
    have h₂ := rangeA (s-x) (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by linarith,by linarith⟩,hp⟩
  by_cases hn : n₀ ≤ A.card
  · obtain ⟨V,hV,b,c⟩ := he A.card hn A P m rfl hm rangeA
      (fun s hs => mem_Icc.mp (mem_filter.mp hs).1) (fun s hs => (mem_filter.mp hs).2)
    exact ⟨V,hV,b.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)),
      fun s hs => c s (hpl s hs)⟩
  · refine ⟨A,Subset.rfl,?_,?_⟩
    · have hcast : (A.card:ℝ) ≤ n₀ := Nat.cast_le.mpr (le_of_not_ge hn)
      have hs : Real.sqrt A.card ≤ K := (Real.sqrt_le_sqrt hcast).trans (le_max_right K₀ _)
      calc
        (A.card:ℝ) = Real.sqrt A.card*Real.sqrt A.card :=
          (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    · intro s hs
      have hp := (mul_pos δ0 (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le hs
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
      exact ⟨x,(mem_filter.mp hx).1,s-x,(mem_filter.mp hx).2,by omega⟩

/-- Transfer a black-box short-interval cover back through the source's
    genuine integer model for a set of controlled fourfold difference. -/
theorem bounded_growth_model_cover (b : ℕ) (δ : ℝ) (δ0 : 0 < δ)
    (h : ShortIntervalCover b (δ/8)) :
    ∃ K : ℝ, 0 < K ∧ ∀ X : Family, X.Nonempty →
      10*(((X+X)-(X+X)).card:ℝ) ≤ (X.card:ℝ)*(Real.log X.card)^b →
      ∃ V ⊆ X, (V.card:ℝ) ≤ K*Real.sqrt X.card ∧ Covers X V δ := by
  obtain ⟨K,hK,short⟩ := short_interval_cover_all b (δ/8) (by positivity) h
  refine ⟨K+1,by positivity,?_⟩
  intro X hX growth
  let S := (X+X).filter (fun s => δ*X.card ≤ ((partners X s).card:ℝ))
  let C := K*Real.sqrt X.card
  let N := ⌈C⌉₊
  let m := 10*((X+X)-(X+X)).card
  obtain ⟨V,hV,hsize,hcover⟩ := short_group_lift X X S δ N hX hX Subset.rfl δ0
    (fun s hs => (mem_filter.mp hs).2) (fun s hs => by
      have sub (x : ℤ) (hx : x ∈ partners X s) : x ∈ X := (mem_filter.mp hx).1
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,Nat.cast_zero]
      positivity) (by
        intro F hF hcard
        have hFn : F.Nonempty := card_pos.mp (by rw [hcard]; exact card_pos.mpr hX)
        have hshort : (m:ℝ) ≤ (F.card:ℝ)*(Real.log F.card)^b := by
          rw [hcard]; dsimp [m]; push_cast; exact growth
        have rangeF : ∀ a ∈ F, 0 ≤ a ∧ a ≤ (m:ℤ) := by
          intro a ha
          have hh := mem_Ico.mp (hF ha)
          simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using And.intro hh.1 hh.2.le
        obtain ⟨B,hB,bc,cv⟩ := short F m hFn hshort rangeF
        refine ⟨B,hB,(Nat.cast_le (α := ℝ)).mp ?_,cv⟩
        rw [hcard] at bc
        exact bc.trans (Nat.le_ceil C))
  have card : (V.card:ℝ) ≤ (K+1)*Real.sqrt X.card := by
    have cap : (N:ℝ) ≤ C+1 := (Nat.ceil_lt_add_one (show 0 ≤ C by unfold C; positivity)).le
    have square : 1 ≤ Real.sqrt X.card := by
      rw [Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg X.card)]
      norm_num
      exact hX
    have hs : (V.card:ℝ) ≤ N := Nat.cast_le.mpr hsize
    unfold C at cap
    nlinarith only [cap,hs,square]
  refine ⟨V,hV,card,?_⟩
  intro s hs
  have hp := (mul_pos δ0 (Nat.cast_pos.mpr (card_pos.mpr hX))).trans_le hs
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact hcover s (mem_filter.mpr ⟨mem_add.mpr ⟨x,(mem_filter.mp hx).1,
    s-x,(mem_filter.mp hx).2,by omega⟩,hs⟩)

end PSCC
