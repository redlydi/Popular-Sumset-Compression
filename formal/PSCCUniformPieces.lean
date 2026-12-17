import PSCCFixedAssembly

namespace PSCC
open Finset Filter
open scoped NNReal Pointwise

set_option maxHeartbeats 1500000 in
theorem section4_piece_parameters_400_uniform :
  ∀ᶠ n : ℕ in atTop, ∀ δ : ℝ, 0 < δ → 1 < Real.log n*δ^9 →
    ∀ A : Family, A.card = n → A.Nonempty →
    ∃ (R : Family) (P : Finset Family) (K C b : ℚ≥0),
      R ⊆ A ∧ P.biUnion id ∪ R = A ∧ (↑P : Set Family).PairwiseDisjoint id ∧
      (P.card:ℝ) ≤ (Real.log n)^400 ∧ differenceEnergy R ≤ (n:ℝ)^3/(Real.log n)^8 ∧
      0 < b ∧ (n:ℝ)/(Real.log n)^400 ≤ (b:ℝ) ∧ (K:ℝ) ≤ (Real.log n)^400 ∧
      (C:ℝ) ≤ (n:ℝ)*(Real.log n)^(9*400) ∧ (∀ X ∈ P, b ≤ (X.card:ℚ≥0)) ∧
      ∀ F : Family, ∃ L : Family → Family,
        ∀ s ∈ F, ∀ X ∈ activePieces A P s (δ/8),
          X.Nonempty ∧ ((X-X).card:ℚ≥0) ≤ K*X.card ∧
          F.filter (fun t => X ∈ activePieces A P t (δ/8)) ⊆ L X+(X-X) ∧
          ((L X).card:ℚ≥0)^2*(K^5*X.card) ≤ C := by
  classical
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have logbig := loglim.eventually_ge_atTop (2:ℝ)
  filter_upwards [logbig,eventually_ge_atTop (1:ℕ)] with n ev hn δ hδ regime A hAn hA
  let L : ℝ := Real.log n
  let α : ℝ := 1/(2*L^8)
  have L2 : 2 ≤ L := ev
  have L1 : 1 ≤ L := by linarith
  have L0 : 0 < L := by linarith
  have hnp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hLpow (k : ℕ) (hk : 0 < k) : 2 ≤ L^k := by
    refine L2.trans ?_
    simpa only [pow_one] using (pow_le_pow_right₀ L1 hk : L^1 ≤ L^k)
  have Lbig : 8/δ ≤ L^200 := section4_uniform_translate_budget L δ L2 hδ (by
    dsimp [L]; linarith only [regime])
  obtain ⟨P,R,disj,disjR,part,pieces,energy,pcount⟩ :=
    energy_greedy_partition A A hA Subset.rfl α (by dsimp [α]; positivity)
  have hR : R ⊆ A := by intro x hx; rw [← part]; exact mem_union_right _ hx
  have hPA (X : Family) (hx : X ∈ P) : X ⊆ A := by
    intro x h
    rw [← part]
    exact mem_union_left _ (mem_biUnion.mpr ⟨X,hx,h⟩)
  have e : differenceEnergy R ≤ (n:ℝ)^3/L^8 := by
    rw [hAn] at energy
    refine energy.trans_eq ?_
    dsimp [α]
    ring
  obtain ⟨pc,_,_,_,own⟩ := section4_piece_parameters A (∅ : Family) P hA L δ L2 hδ Lbig
    pcount hPA pieces
  let K : ℚ≥0 := (⌈L^200⌉₊ : ℕ)
  let C : ℚ≥0 := (⌈(n:ℝ)*L^(7*400)⌉₊ : ℕ)
  let b : ℚ≥0 := (⌈(n:ℝ)/L^400⌉₊ : ℕ)
  have hp200 : L^200 ≤ L^400 := pow_le_pow_right₀ L1 (by norm_num)
  have Klo : L^200 ≤ (K:ℝ) := by simpa [K] using Nat.le_ceil (L^200)
  have Khi : (K:ℝ) ≤ L^400 := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ L^200 by positivity)
    have h2 := hLpow 200 (by norm_num)
    have heq : L^400 = L^200*L^200 := by rw [show (400:ℕ) = 200+200 by norm_num,pow_add]
    rw [heq]
    change ((⌈L^200⌉₊:ℕ):ℝ) ≤ _
    nlinarith only [hh,h2,sq_nonneg (L^200-2)]
  have Clo : (n:ℝ)*L^(7*400) ≤ (C:ℝ) := by simpa [C] using Nat.le_ceil ((n:ℝ)*L^(7*400))
  have Chi : (C:ℝ) ≤ (n:ℝ)*L^(9*400) := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)*L^(7*400) by positivity)
    have ha := one_le_mul_of_one_le_of_one_le hn1 (one_le_pow₀ L1 (n := 7*400))
    have hb := mul_le_mul_of_nonneg_right (hLpow (2*400) (by norm_num))
      (show 0 ≤ (n:ℝ)*L^(7*400) by positivity)
    have heq : (n:ℝ)*L^(9*400) = L^(2*400)*((n:ℝ)*L^(7*400)) := by
      rw [show (9*400:ℕ) = 2*400+7*400 by norm_num,pow_add]; ring
    rw [heq]
    change ((⌈(n:ℝ)*L^(7*400)⌉₊:ℕ):ℝ) ≤ _
    nlinarith only [hh,ha,hb]
  have blo : (n:ℝ)/L^400 ≤ (b:ℝ) := by simpa [b] using Nat.le_ceil ((n:ℝ)/L^400)
  have bpos : 0 < b := by
    have hh : (0:ℝ) < b := (by positivity : 0 < (n:ℝ)/L^400).trans_le blo
    exact_mod_cast hh
  have bsmall (X : Family) (hX : X ∈ P) : b ≤ (X.card:ℚ≥0) := by
    have H := (own X hX).2.1
    rw [hAn] at H
    have hh := (div_le_div_of_nonneg_left hnp.le (by positivity : 0 < L^200) hp200).trans H
    have hh' := Nat.ceil_mono hh
    rw [Nat.ceil_natCast] at hh'
    exact Nat.cast_le.mpr hh'
  refine ⟨R,P,K,C,b,hR,part,disj,pc.trans hp200,e,bpos,blo,Khi,Chi,bsmall,?_⟩
  intro F
  obtain ⟨_,K',T,kc,hh⟩ := section4_piece_parameters A F P hA L δ L2 hδ Lbig pcount hPA pieces
  have hK' : K' ≤ K := by
    exact_mod_cast kc.trans Klo
  refine ⟨T,?_⟩
  intro s hs X hX
  have XP : X ∈ P := (mem_filter.mp hX).1
  obtain ⟨hne,size,diff,cover,count⟩ := hh X XP
  refine ⟨hne,diff.trans (mul_le_mul_right' hK' _),cover,?_⟩
  have hp : (X.card:ℝ) ≤ n := by rw [← hAn]; exact_mod_cast card_le_card (hPA X XP)
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) count 2
  have h2 := pow_le_pow_left₀ (NNRat.cast_nonneg K) Khi 5
  have h3 := mul_le_mul h2 hp (Nat.cast_nonneg _) (by positivity : 0 ≤ (L^400)^5)
  have h4 := mul_le_mul h1 h3 (by positivity : 0 ≤ (K:ℝ)^5*(X.card:ℝ))
    (by positivity : 0 ≤ (L^400)^2)
  have hf : (L^400)^2 * ((L^400)^5 * (n:ℝ)) = (n:ℝ)*L^(7*400) := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc, ← pow_add]
    ring
  exact_mod_cast (h4.trans (hf.le.trans Clo))

end PSCC
