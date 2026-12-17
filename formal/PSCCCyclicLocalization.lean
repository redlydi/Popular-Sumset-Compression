import PSCCBohrRadii
import PSCCBohrSurvivors
import PSCCSpectrumSpan

namespace PSCC
open Finset
open scoped Pointwise

/-- Assemble the actual spectral split, Bohr radii, and two analytic
    tests in §5. The remaining outside inputs are the numerical radius
    budgets, the integer model transfer, and payment for the exceptions. -/
theorem finite_cyclic_localization {N : ℕ} [NeZero N] (A S : Finset (ZMod N))
    (hA : A.Nonempty) (δ : ℝ) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (m j : ℕ)
    (hm : m < N) (hj : 0 < j) (M : ℝ)
    (popular : ∀ s ∈ S, δ*A.card ≤ ((A.filter fun x => s-x ∈ A).card:ℝ))
    (radii :
      let e := δ/100
      let κ := e^2/1000
      ∀ k : ℕ, 0 < k →
        (k:ℝ)*(κ/2)^2/4 ≤ (2/κ)*Real.log ((N:ℝ)/(m+1))+(κ/2)^2/4 →
        let t := e/(1000*k)
        (k:ℝ)*Real.log (2/t) ≤ j*Real.log (1+e^2/2) ∧
        (k:ℝ)*Real.log (4/(t/j)) ≤ j*Real.log 2 ∧
        M ≤ (N:ℝ)*((t/j/(2*j))/2)^k) :
    let n : ℝ := A.card
    let e := δ/100
    let τ := δ^2/64
    let κ := e^2/1000
    ∃ (C T E E₁ E₂ Q W : Finset (ZMod N)),
      C ⊆ A ∧ T = S \ (E₁ ∪ E₂) ∧ E₁ ⊆ S ∧ E₂ ⊆ S ∧ E.card ≤ 2*m ∧ (∀ d ∈ E, -d ∈ E) ∧
      (∀ U ⊆ E₁, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
        (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
      (∀ U ⊆ E₂, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
        (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
      (∀ s ∈ T, δ*n/2 ≤ ((C.filter fun x => s-x ∈ A).card:ℝ)) ∧
      ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ ∧
      ((Q+W).card:ℝ) ≤ 2*Q.card ∧ M ≤ Q.card ∧ M ≤ W.card ∧
      (∀ x ∈ Q, ‖cyclicPhase 1 x‖ ≤ 1/20) ∧ (∀ x ∈ W, ‖cyclicPhase 1 x‖ ≤ 1/20) := by
  classical
  intro n e τ κ
  let u (x : ZMod N) : ℝ := if x ∈ A then 1 else 0
  have n0 : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hA)
  have e0 : 0 < e := by dsimp [e]; positivity
  have e1 : e ≤ 1/100 := by dsimp [e]; linarith
  have κ0 : 0 < κ := by dsimp [κ]; positivity
  have κ1 : κ ≤ 2 := by
    have H := pow_le_pow_left₀ e0.le e1 2
    dsimp [κ]; nlinarith only [H]
  have gap : 0 < e^2/16-κ := by dsimp [κ]; nlinarith only [sq_pos_of_pos e0]
  have energy : (∑ x, u x^2) = n := by
    have eq (x : ZMod N) : u x^2 = if x ∈ A then (1:ℝ) else 0 := by
      unfold u; split <;> norm_num
    simp_rw [eq]
    rw [sum_boole]; simp [n]
  obtain ⟨R,E0,Γ,oneΓ,Ec,Rs,rank,span,rem⟩ :=
    cyclic_spectral_span u n κ n0 κ0 κ1 m hm energy
  let residual (x : ZMod N) := (cyclicSynthesis (fun a =>
    if a ∈ R then cyclicCoeffs (fun x => (u x:ℂ)) a else 0) x).re
  let corr (d : ZMod N) := ∑ x, residual x*residual (x-d)
  let E := (univ : Finset (ZMod N)).filter (fun d => κ*n < |corr d|)
  have Esub : E ⊆ E0 := by
    intro d hd
    by_contra hf
    exact (not_lt_of_ge (rem d hf)) (mem_filter.mp hd).2
  have Eeven (d : ZMod N) (hd : d ∈ E) : -d ∈ E := by
    have eq : corr (-d) = corr d := by
      unfold corr
      have H := Equiv.sum_comp (Equiv.addRight d) (fun x => residual x*residual (x-d))
      change (∑ x, residual (x+d)*residual ((x+d)-d)) = _ at H
      simpa only [add_sub_cancel_right,sub_neg_eq_add,mul_comm] using H
    exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp hd).2⟩
  let k := Γ.card
  let t := e/(1000*k)
  have kp : 0 < k := card_pos.mpr ⟨1,oneΓ⟩
  have kr : 0 < (k:ℝ) := Nat.cast_pos.mpr kp
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have t0 : 0 < t := by unfold t; positivity
  have ts : t ≤ 1/100000 := by
    unfold t
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [e1,k1]
  obtain ⟨bp,bq,bm⟩ := radii k kp rank
  obtain ⟨r,hr,q,hq,stable,dbl,wsize,qsize⟩ :=
    phaseBohr_three_radii Γ cyclicPhase t e j t0 (by linarith) hj bp bq
  let B := phaseBohr Γ cyclicPhase r
  let Q := phaseBohr Γ cyclicPhase q
  let W := phaseBohr Γ cyclicPhase (t/j/(2*j))
  have rk : 0 ≤ r := (le_of_lt t0).trans hr.1
  have bne : B.Nonempty := ⟨0, phaseBohr_zero Γ cyclicPhase rk⟩
  have bs (z : ZMod N) (hz : z ∈ B) : -z ∈ B := phaseBohr_neg Γ cyclicPhase hz
  let f := bohrAverage B (bohrAverage B u)
  let w (x : ZMod N) : ℝ := if x ∈ A ∧ f x < τ then 1 else 0
  let E₁ := S.filter fun s => e*n < |finiteCorrelation (bohrReject B 1 u) w s|
  let E₂ := S.filter fun s => e*n < |finiteCorrelation (bohrReject B 2 u) u s|
  let T := S.filter fun s => |finiteCorrelation (bohrReject B 1 u) w s| ≤ e*n ∧
                            |finiteCorrelation (bohrReject B 2 u) u s| ≤ e*n
  let C := A.filter fun x => τ ≤ f x
  have close (a : ZMod N) (ha : a ∉ R) :
      ‖1-cyclicBohrMultiplier B a‖ ≤ e/20 := by
    obtain ⟨T,U,hT,hU,hD,he⟩ := span a ha
    rw [he]
    refine (cyclicBohr_span_multiplier Γ T U r rk hT hU hD).trans ?_
    have hkr := mul_le_mul_of_nonneg_left hr.2.le kr.le
    change (k:ℝ)*r ≤ (k:ℝ)*(2*t) at hkr
    have kt : (k:ℝ)*(2*t)=e/500 := by unfold t; field_simp; ring
    rw [kt] at hkr
    change 2*Real.pi*((k:ℝ)*r) ≤ _
    exact (mul_le_mul_of_nonneg_left hkr (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right Real.pi_le_four e0.le,e0.le])
  have Udot : graphDot u u ≤ n := by simpa [graphDot,← pow_two] using energy.le
  have Wdot : graphDot w w ≤ n := by
    refine (sum_le_sum (g := fun x => u x*u x) (fun x _ => ?_)).trans Udot
    by_cases h : x ∈ A <;> by_cases ht : f x < τ <;> simp [u,w,h,ht]
  have card_bound (p : ℕ) (hp : p=1 ∨ p=2) (v : ZMod N → ℝ)
      (hv : graphDot v v ≤ n) (U : Finset (ZMod N))
      (ind : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E)
      (exc : ∀ s ∈ U, e*n < |finiteCorrelation (bohrReject B p u) v s|) :
      (U.card:ℝ) ≤ (e^2/16-κ)⁻¹ := by
    by_cases hU : U.Nonempty
    · have hsmall : (p:ℝ)*(e/20) ≤ e/2 := by
        rcases hp with rfl | rfl <;> norm_num <;> linarith only [e0]
      refine cyclic_bohr_test_independence B U E R bne hU u v p hp n e κ (e/20)
        n0 e0.le κ0.le (by positivity) hsmall gap bs Rs hv energy.le close
        (fun d hd => by
          have hc : |corr d| ≤ κ*n := le_of_not_gt (fun h => hd (mem_filter.mpr ⟨mem_univ _,h⟩))
          simpa [corr,residual,graphDot,mul_comm] using hc) ind ?_
      intro s hs
      change e*n < |finiteCorrelation v (bohrReject B p u) s|
      rw [finiteCorrelation_comm]
      exact exc s hs
    · rw [not_nonempty_iff_eq_empty.mp hU,card_empty,Nat.cast_zero]
      exact inv_nonneg.mpr gap.le
  have lf : (∀ s ∈ T, δ*n/2 ≤ ((C.filter fun x => s-x ∈ A).card:ℝ)) ∧
      ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ :=
    bohr_test_survivor_localization A S Q B hA bne bs δ δ0 δ1 popular stable
  have j1 : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have jp : 0 < (j:ℝ) := Nat.cast_pos.mpr hj
  have hle : t/j ≤ t := div_le_self t0.le j1
  have wle : t/j/(2*j) ≤ t/j := by
    apply div_le_self (by positivity)
    linarith only [j1]
  refine ⟨C,T,E,E₁,E₂,Q,W,filter_subset _ _,?_,filter_subset _ _,filter_subset _ _,(card_le_card Esub).trans Ec,Eeven,?_,?_,lf.1,lf.2.1,lf.2.2,dbl,?_,?_,?_,?_⟩
  · ext s
    simp [T,E₁,E₂,not_lt]
    tauto
  · intro U hU h
    exact card_bound 1 (Or.inl rfl) w Wdot U h (fun s hs => (mem_filter.mp (hU hs)).2)
  · intro U hU h
    exact card_bound 2 (Or.inr rfl) u Udot U h (fun s hs => (mem_filter.mp (hU hs)).2)
  · exact bm.trans (by simpa only [ZMod.card] using qsize)
  · exact bm.trans (by simpa only [ZMod.card] using wsize)
  · intro x hx
    exact (((mem_phaseBohr Γ cyclicPhase q x).mp hx) _ oneΓ).trans
      (by linarith only [hq.2,hle,ts])
  · intro x hx
    exact (((mem_phaseBohr Γ cyclicPhase (t/j/(2*j)) x).mp hx) _ oneΓ).trans
      (by linarith only [wle,hle,ts])

end PSCC
