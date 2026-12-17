import PSCCFixedAssembly
import PSCCUniformAssembly
import PSCCUniformRepeat

namespace PSCC
open Finset Filter
open scoped Pointwise

def UniformShortIntervalCover (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (Delta : ℝ) (A S : Family) (m : ℕ),
      (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      A.card = n → (m:ℝ) ≤ (n:ℝ)*(Real.log n)^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
      (∀ s ∈ S, Delta*n ≤ ((partners A s).card:ℝ)) →
      ∃ V ⊆ A, (V.card:ℝ) ≤ C*Delta^(-7/2:ℝ)*(Real.log (2/Delta))^2*Real.sqrt n ∧
        ∀ s ∈ S, CoversSum V s

/-- Uniform §4 package: one paid exceptional family and at most 2/δ
    accurate models, all of original-scale logarithmic size. -/
def UniformSection4Models (b : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (δ : ℝ) (A : Family), 0 < δ → δ < 1 → A.card = n → A.Nonempty →
      1 < Real.log n*δ^9 →
      ∃ (V W J : Family) (pivot : ℤ → ℤ),
        V ⊆ A ∧ (V.card:ℝ) ≤ C*(δ^5)⁻¹*Real.sqrt n ∧
        (∀ s : ℤ, δ*n ≤ ((partners A s).card:ℝ) → s ∉ W → CoversSum V s) ∧
        (J.card:ℝ) ≤ 2/δ ∧ (∀ s ∈ W, pivot s ∈ J) ∧
        ∀ j ∈ J, ∃ U ⊆ A, (δ/2)*(n:ℝ) ≤ U.card ∧
          (∀ s ∈ W, pivot s = j → (δ/2)*(n:ℝ) ≤ ((partners U s).card:ℝ)) ∧
          10*(((U+U)-(U+U)).card:ℝ) ≤ (U.card:ℝ)*(Real.log U.card)^b


theorem uniform_model_lift (b n₀ : ℕ) (C : ℝ) (hC : 0 < C)
    (short : ∀ (n : ℕ), n₀ ≤ n → ∀ (Delta : ℝ) (A S : Family) (m : ℕ),
      (Real.log n)^(-2/17:ℝ) ≤ Delta → Delta ≤ 1 →
      A.card = n → (m:ℝ) ≤ (n:ℝ)*(Real.log n)^b →
      (∀ a ∈ A, 0 ≤ a ∧ a ≤ (m:ℤ)) →
      (∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ)) →
      (∀ s ∈ S, Delta*n ≤ ((partners A s).card:ℝ)) →
      ∃ V ⊆ A, (V.card:ℝ) ≤ C*Delta^(-7/2:ℝ)*(Real.log (2/Delta))^2*Real.sqrt n ∧
        ∀ s ∈ S, CoversSum V s)
    (U : Family) (δ : ℝ) (hd : 0 < δ) (hd1 : δ ≤ 1) (hU : U.Nonempty)
    (hUn : n₀ ≤ U.card) (hUd : (Real.log U.card)^(-2/17:ℝ) ≤ δ/16)
    (growth : 10*(((U+U)-(U+U)).card:ℝ) ≤ (U.card:ℝ)*(Real.log U.card)^b) :
    ∃ V ⊆ U, (V.card:ℝ) ≤ C*(δ/16)^(-7/2:ℝ)*(Real.log (2/(δ/16)))^2*Real.sqrt U.card ∧
      Covers U V (δ/2) := by
  classical
  let S := (U+U).filter (fun s => δ/2*U.card ≤ ((partners U s).card:ℝ))
  let cost := C*(δ/16)^(-7/2:ℝ)*(Real.log (2/(δ/16)))^2*Real.sqrt U.card
  let N := ⌊cost⌋₊
  let m := 10*((U+U)-(U+U)).card
  have hc : 0 ≤ cost := by
    have dd : 0 < δ/16 := by positivity
    dsimp [cost]; positivity
  obtain ⟨V,hV,hsize,hcover⟩ := short_group_lift U U S (δ/2) N hU hU Subset.rfl (by positivity)
    (fun s hs => (mem_filter.mp hs).2) (fun s _ => by
      have sub (x : ℤ) (hx : x ∈ partners U s) : x ∈ U := (mem_filter.mp hx).1
      rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,Nat.cast_zero]
      positivity) (by
        intro F hF hcard
        have hshort : (m:ℝ) ≤ (U.card:ℝ)*(Real.log U.card)^b := by
          dsimp [m]; push_cast; exact growth
        have rangeF : ∀ a ∈ F, 0 ≤ a ∧ a ≤ (m:ℤ) := by
          intro a ha
          have hh := mem_Ico.mp (hF ha)
          simpa only [m,Nat.cast_mul,Nat.cast_ofNat] using And.intro hh.1 hh.2.le
        let P := (Icc (0:ℤ) (2*(m:ℤ))).filter (fun s => δ/16*U.card ≤ ((partners F s).card:ℝ))
        obtain ⟨B,hB,bc,cv⟩ := short U.card hUn (δ/16) F P m
          hUd (by linarith) hcard hshort rangeF
          (fun s hs => mem_Icc.mp (mem_filter.mp hs).1) (fun s hs => (mem_filter.mp hs).2)
        refine ⟨B,hB, (Nat.le_floor_iff hc).mpr bc,?_⟩
        intro s hs
        rw [hcard,show δ/2/8 = δ/16 by ring] at hs
        have H := (mul_pos (by positivity : 0 < δ/16) (Nat.cast_pos.mpr (card_pos.mpr hU))).trans_le hs
        obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp H)
        have h₁ := rangeF x (mem_filter.mp hx).1
        have h₂ := rangeF (s-x) (mem_filter.mp hx).2
        exact cv s (mem_filter.mpr ⟨mem_Icc.mpr ⟨by linarith,by linarith⟩,hs⟩))
  refine ⟨V,hV,(Nat.cast_le.mpr hsize).trans (Nat.floor_le hc),?_⟩
  intro s hs
  have hp := (mul_pos (by positivity : 0 < δ/2) (Nat.cast_pos.mpr (card_pos.mpr hU))).trans_le hs
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hp)
  exact hcover s (mem_filter.mpr ⟨mem_add.mpr ⟨x,(mem_filter.mp hx).1,
    s-x,(mem_filter.mp hx).2,by omega⟩,hs⟩)

theorem uniform_model_threshold_eventually (n₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ δ u : ℝ, 0 < δ → 1 < Real.log n*δ^9 →
      (δ/2)*(n:ℝ) ≤ u → (n₀:ℝ) ≤ u ∧ 0 < u ∧ (Real.log u)^(-2/17:ℝ) ≤ δ/16 := by
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have pp := lim.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/153)).eventually_ge_atTop 32)
  filter_upwards [lim.eventually_ge_atTop (max 4 (2*Real.log ((n₀:ℝ)+1))),pp,
    eventually_ge_atTop (1:ℕ)] with n hL hp hn δ u hd regime hu
  let L := Real.log (n:ℝ)
  have L4 : 4 ≤ L := (le_max_left _ _).trans hL
  have L0 : 0 < L := by linarith
  have n0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have u0 : 0 < u := (by positivity : 0 < δ/2*(n:ℝ)).trans_le hu
  have den : 1 ≤ δ^9*L := by dsimp [L]; linarith only [regime]
  have logu := section4_log_size_comparison n u δ n0 hd hu
    (section4_uniform_log_threshold L δ L4 hd den)
  have nsmall : (n₀:ℝ) ≤ u := by
    have h : Real.log ((n₀:ℝ)+1) ≤ Real.log u := by linarith only [logu,(le_max_right _ _).trans hL]
    have h' := (Real.log_le_log_iff (by positivity) u0).mp h
    linarith
  have dlow : L^(-1/9:ℝ) ≤ δ := by
    apply le_of_pow_le_pow_left₀ (by norm_num : (9:ℕ)≠0) hd.le
    rw [← Real.rpow_natCast,← Real.rpow_mul L0.le,show (-1/9:ℝ)*((9:ℕ):ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
    rw [← one_div]
    exact (div_le_iff₀ L0).mpr den
  have Lhalf : 0 < L/2 := by positivity
  have two : (2:ℝ)^(2/17:ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num : (2/17:ℝ)≤1)
  have hx : 32*L^(-2/17:ℝ) ≤ L^(-1/9:ℝ) := by
    calc
      _ ≤ L^(1/153:ℝ)*L^(-2/17:ℝ) := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = _ := by rw [← Real.rpow_add L0,show (1/153:ℝ)+ -2/17= -1/9 by norm_num]
  refine ⟨nsmall,u0,?_⟩
  calc
    _ ≤ (L/2)^(-2/17:ℝ) :=
      Real.rpow_le_rpow_of_nonpos Lhalf logu (by norm_num)
    _ = L^(-2/17:ℝ)*(2:ℝ)^(2/17:ℝ) := by
      rw [div_eq_mul_inv,Real.mul_rpow L0.le (by norm_num),Real.inv_rpow (by norm_num : (0:ℝ)≤2),
        show (-2/17:ℝ)= -(2/17) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ)≤2),inv_inv]
    _ ≤ L^(-2/17:ℝ)*2 := mul_le_mul_of_nonneg_left two (by positivity)
    _ ≤ δ/16 := by linarith only [hx,dlow]


set_option maxHeartbeats 1000000 in
theorem uniform_large_threshold_of_models (b : ℕ)
    (models : UniformSection4Models b) (short : UniformShortIntervalCover b) :
    UniformLargeThreshold := by
  classical
  obtain ⟨C₀,hC₀,hm⟩ := models
  obtain ⟨C,hC,hs⟩ := short
  obtain ⟨n₀,hshort⟩ := eventually_atTop.mp hs
  obtain ⟨N,hbig⟩ := eventually_atTop.mp (hm.and (uniform_model_threshold_eventually n₀))
  let C₁ := (2*25016*96*(16:ℝ)^(7/2:ℝ))*(C+1)
  have C₁p : 0 < C₁ := by dsimp [C₁]; positivity
  let G := C₀+C₁+(N:ℝ)
  have Gp : 0 < G := by dsimp [G]; positivity
  refine ⟨G,Gp,?_⟩
  intro δ hd hd1 A hA regime
  let n := A.card
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr (card_pos.mpr hA)
  have dp : 0 < (δ^5)⁻¹ := by positivity
  by_cases hn : N ≤ n
  · obtain ⟨hmodel,hthreshold⟩ := hbig n hn
    obtain ⟨V,W,J,pivot,sub,cost,covered,hJ,hpivot,groups⟩ := hmodel δ A hd hd1 rfl hA regime
    let Δ := δ/16
    let z := Real.log (2/Δ)
    let R := C*Δ^(-7/2:ℝ)*z^2
    have Δ0 : 0 < Δ := by dsimp [Δ]; positivity
    have R0 : 0 ≤ R := by dsimp [R]; positivity
    have each (j : ℤ) :
        ∃ B ⊆ A, (B.card:ℝ) ≤ R*Real.sqrt n ∧
          (j ∈ J → ∀ s ∈ W, pivot s = j → CoversSum B s) := by
      by_cases hj : j ∈ J
      · obtain ⟨U,subU,hUlow,hpop,hgrowth⟩ := groups j hj
        obtain ⟨Ucut,Up,Ud⟩ := hthreshold δ U.card hd regime hUlow
        have hU : U.Nonempty := card_pos.mp (Nat.cast_pos.mp Up)
        obtain ⟨B,hB,hcost,hcover⟩ := uniform_model_lift b n₀ C hC hshort U δ hd hd1.le
          hU (Nat.cast_le.mp Ucut) Ud hgrowth
        have subsize : (U.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_card subU)
        refine ⟨B,hB.trans subU,hcost.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt subsize) R0),?_⟩
        intro _ s hs hp
        exact hcover s ((mul_le_mul_of_nonneg_left subsize (by positivity)).trans (hpop s hs hp))
      · exact ⟨∅,empty_subset _,by simp [mul_nonneg R0 (Real.sqrt_nonneg _)],fun h => (hj h).elim⟩
    choose B hB cB cvB using each
    let U := J.biUnion B
    have hUA : U ⊆ A := by intro x hx; obtain ⟨j,_,hm⟩ := mem_biUnion.mp hx; exact hB j hm
    have hsum : (U.card:ℝ) ≤ ∑ j ∈ J, ((B j).card:ℝ) := by exact_mod_cast card_biUnion_le
    have hcost : (U.card:ℝ) ≤ (J.card:ℝ)*(R*Real.sqrt n) :=
      hsum.trans ((sum_le_sum (fun j _ => cB j)).trans_eq (by simp))
    have Rlarge : R ≤ 25016*(C+1)*Δ^(-7/2:ℝ)*z^2 := by
      dsimp [R]
      have h : C ≤ 25016*(C+1) := by linarith
      gcongr
    have hpay : (U.card:ℝ) ≤ C₁*(δ^5)⁻¹*Real.sqrt n :=
      hcost.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right Rlarge (Real.sqrt_nonneg _))
        (Nat.cast_nonneg J.card)).trans (paper_uniform_models_payment n δ C J.card n0.le hd hd1.le hC.le hJ))
    refine ⟨V∪U,union_subset sub hUA,?_,?_⟩
    · have hsum : ((V∪U).card:ℝ) ≤ (V.card:ℝ)+U.card := by exact_mod_cast card_union_le V U
      refine hsum.trans ((add_le_add cost hpay).trans ?_)
      calc
        _ = (C₀+C₁)*(δ^5)⁻¹*Real.sqrt n := by ring
        _ ≤ _ := by gcongr; dsimp [G]; linarith only [Nat.cast_nonneg (α:=ℝ) N]
    · intro s hs
      by_cases h : s ∈ W
      · exact coversSum_of_subset (fun x hx => mem_union_right _
          (mem_biUnion.mpr ⟨pivot s,hpivot s h,hx⟩)) (cvB (pivot s) (hpivot s h) s h rfl)
      · exact coversSum_of_subset subset_union_left (covered s hs h)
  · have hsmall : (n:ℝ) ≤ N := by exact_mod_cast (lt_of_not_ge hn).le
    have n1 : (1:ℝ) ≤ n := by exact_mod_cast (card_pos.mpr hA : 1 ≤ A.card)
    have hs : 1 ≤ Real.sqrt n := by simpa using Real.sqrt_le_sqrt n1
    have d1 : 1 ≤ (δ^5)⁻¹ := (one_le_inv₀ (by positivity)).mpr (pow_le_one₀ hd.le hd1.le)
    refine ⟨A,Subset.rfl,?_,?_⟩
    · calc
        _ ≤ (N:ℝ) := hsmall
        _ ≤ G := by dsimp [G]; linarith
        _ ≤ G*(δ^5)⁻¹*Real.sqrt n := by
          simpa only [one_mul,mul_one] using mul_le_mul
            (mul_le_mul_of_nonneg_left d1 Gp.le) hs (by norm_num : (0:ℝ) ≤ 1) (by positivity)
    · intro s hs
      have hh := (mul_pos hd n0).trans_le hs
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      exact ⟨x,hx1,s-x,hx2,by omega⟩

theorem uniform_bound_of_models (b : ℕ)
    (models : UniformSection4Models b) (short : UniformShortIntervalCover b) :
    UniformBound := uniform_bound_of_large_threshold (uniform_large_threshold_of_models b models short)

end PSCC

