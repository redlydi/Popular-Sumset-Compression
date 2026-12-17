import PSCCIntegerLocalization
import PSCCBohrEntropy

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- §5 localization on a short interval, with the actual asymptotic
    radius and spectral-exception budgets substituted. -/
theorem short_interval_localization (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (b : ℕ) :
    ∃ n₀ : ℝ, ∀ (A S : Family) (m : ℕ), n₀ ≤ (A.card:ℝ) →
      let n : ℝ := A.card
      let L := Real.log n
      (m:ℝ) ≤ n*L^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
      (∀ s ∈ S, δ*n ≤ ((partners A s).card:ℝ)) →
      let τ := δ^2/64
      let e := δ/100
      let κ := e^2/1000
      ∃ (C T E E₁ E₂ Q W : Family),
        C ⊆ A ∧ T = S \ (E₁ ∪ E₂) ∧ E₁ ⊆ S ∧ E₂ ⊆ S ∧
        (E.card:ℝ) ≤ n/L^(2*b+14) ∧
        (∀ s ∈ S, ∀ t ∈ S, s-t ∈ E ↔ t-s ∈ E) ∧
        (∀ U ⊆ E₁, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
          (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
        (∀ U ⊆ E₂, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
          (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
        (∀ s ∈ T, δ*n/2 ≤ reps C A s) ∧
        ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ ∧
        ((Q+W).card:ℝ) ≤ 2*Q.card ∧
        n^(99/100:ℝ) ≤ Q.card ∧ n^(99/100:ℝ) ≤ W.card := by
  let B := 2*b+14
  let e := δ/100
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (short_radius_budget_eventually e 80 ep (by norm_num) (b+B))
  refine ⟨max (Real.exp 1) n₀,?_⟩
  intro A S m hn n L short boundA boundS popular τ ε κ
  have np : 0 < n := (Real.exp_pos 1).trans_le ((le_max_left _ _).trans hn)
  have L1 : 1 ≤ L := (Real.le_log_iff_exp_le np).mpr ((le_max_left _ _).trans hn)
  have n1 : 1 ≤ n := (Real.one_le_exp (by norm_num)).trans ((le_max_left _ _).trans hn)
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp np)
  let N := 20*(m+1)
  have mcard : A.card ≤ m+1 := by
    have H := card_le_card (show A ⊆ Icc (0:ℤ) m from fun a ha => mem_Icc.mpr (boundA a ha))
    simpa [Int.card_Icc] using H
  have nN : n ≤ N := by
    have H : A.card ≤ N := mcard.trans (by dsimp [N]; omega)
    exact Nat.cast_le.mpr H
  let j := ⌈L⌉₊
  let k₀ := ⌊n/(2*L^B)⌋₊
  have jL : L ≤ (j:ℝ) := Nat.le_ceil L
  have j2 : (j:ℝ) ≤ 2*L := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have jp : 0 < j := Nat.cast_pos.mp ((show (0:ℝ) < L from by linarith only [L1]).trans_le jL)
  have d0 : 0 < 2*L^B := by positivity
  have klt : (k₀:ℝ) < N := by
    have h := Nat.floor_le (div_nonneg np.le d0.le)
    have H : n/(2*L^B) < n := (div_lt_iff₀ d0).mpr (by
      have hh := one_le_pow₀ L1 (n:=B)
      nlinarith only [mul_le_mul_of_nonneg_left hh np.le,np])
    exact (h.trans_lt H).trans_le nN
  have nmodel : (N:ℝ)/(k₀+1) ≤ 80*L^(b+B) := by
    have Nh : (N:ℝ) ≤ 40*n*L^b := by
      have H : 1 ≤ n*L^b := one_le_mul_of_one_le_of_one_le n1 (one_le_pow₀ L1)
      dsimp [N]
      push_cast
      linarith only [short,H]
    have kl : n/(2*L^B) ≤ (k₀:ℝ)+1 := (Nat.lt_floor_add_one _).le
    apply (div_le_iff₀ (by positivity : 0 < (k₀:ℝ)+1)).mpr
    have H := mul_le_mul_of_nonneg_left kl (by positivity : 0 ≤ 80*L^(b+B))
    refine Nh.trans ?_
    convert H using 1
    rw [pow_add]
    field_simp
    ring
  have rads (k : ℕ) := h₀ n ((le_max_right _ _).trans hn) N k₀ j k nN nmodel jL j2
  obtain ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,esize,even,bb₁,bb₂,pop,cd,td,dbl,qs,ws⟩ :=
    finite_integer_localization A S m k₀ j hA boundA boundS (Nat.cast_lt.mp klt) jp
      δ (n^(99/100:ℝ)) δ0 δ1 popular (fun k hk => rads k hk)
  refine ⟨C,T,E,E₁,E₂,Q,W,csub,te,es₁,es₂,?_,(fun s hs t ht => even s t hs ht),
    bb₁,bb₂,pop,cd,td,dbl,qs,ws⟩
  have H := mul_le_mul_of_nonneg_left (Nat.floor_le (div_nonneg np.le d0.le)) (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ ≤ 2*(k₀:ℝ) := by exact_mod_cast esize
    _ ≤ 2*(n/(2*L^B)) := H
    _ = _ := by change 2*(n/(2*L^B))=n/L^B; ring

end PSCC
