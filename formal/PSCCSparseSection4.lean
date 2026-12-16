import PSCCGraphRound
import PSCCEnergy
import Mathlib.Tactic.FieldSimp
import PSCCGraphCost
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace PSCC
open Finset

/-- Common anchors for intersecting representation subfamilies. The
additional partner condition for row v places each anchor in A itself. -/
theorem sparse_common_anchors (A : Family) (C : ℤ → Family) (s v : ℤ)
    (hs : C s ⊆ partners A s) (hv : C v ⊆ partners A v) :
    let U := ((C s) ∩ (C v)).image (fun x => v-x)
    U ⊆ A ∧ U ⊆ graphAnchors A s v ∧ U.card = ((C s) ∩ (C v)).card := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp (hv (mem_inter.mp hx).2)).2
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_image_of_mem _ (hs (mem_inter.mp hx).1)
  · apply card_image_of_injOn
    intro x _ y _ h
    dsimp at h
    omega

/-- One deterministic sparse-repair round on prescribed good rows. -/
theorem sparse_repair_round_finite (A T X E : Family) (N C : ℤ → Family)
    (rho : ℝ) (rho0 : 0 < rho) (rho1 : rho ≤ 1) (k b : ℕ) (hb : 0 < b)
    (pRow pDiff : ℝ) (hr0 : 0 < pRow) (hr1 : pRow ≤ 1)
    (hd0 : 0 < pDiff) (hd1 : pDiff ≤ 1)
    (hA : A.Nonempty) (hX : X.Nonempty) (hT : T.Nonempty) (hE : E.Nonempty)
    (inh : ∀ s ∈ T, C s ⊆ partners A s)
    (inX : ∀ v ∈ X, C v ⊆ partners A v)
    (subN : ∀ s ∈ T, N s ⊆ X)
    (rowBudget : ⌈(Real.log T.card+1)/pRow⌉₊ ≤ b)
    (degree : ∀ s ∈ T, pRow*X.card+((k*b:ℕ):ℝ) ≤ ((N s).card:ℝ))
    (diffSub : ∀ s ∈ T, ∀ v ∈ N s, s-v ∈ E)
    (good : ∀ s ∈ T, ∀ v ∈ N s, rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C v)).card:ℝ))
    (diffDensity : pDiff*E.card ≤ (k:ℝ)) :
    ∃ B ⊆ A, B.card ≤ ⌈(Real.log T.card+1)/(rho^2/2)⌉₊ *
      (k*b+⌈(Real.log T.card+1)/pDiff⌉₊) ∧ ∀ s ∈ T, CoversSum B s := by
  classical
  obtain ⟨rows,hrows,hrowsCard,hrowsHits⟩ :=
    finite_many_hits_log X T N k b pRow hb hr0 hr1 hX hT rowBudget subN degree
  obtain ⟨diffs,_,hdiffsCard,hdiffsHits⟩ :=
    finite_neighbor_differences_hit T rows E N pDiff hd0 hd1 hE hT
      (fun s hs v hv => diffSub s hs v (mem_inter.mp hv).2)
      (by intro s hs; exact diffDensity.trans (by exact_mod_cast hrowsHits s hs))
  let v : ℤ → ℤ := fun s => if hs : s ∈ T then Classical.choose (hdiffsHits s hs) else 0
  let d : ℤ → ℤ := fun s => s-v s
  have hv (s : ℤ) (hs : s ∈ T) : v s ∈ rows ∩ N s ∧ d s ∈ diffs := by
    simpa only [v,d,dif_pos hs] using Classical.choose_spec (hdiffsHits s hs)
  let U (s : ℤ) := ((C s) ∩ (C (v s))).image (fun x => v s-x)
  have hU (s : ℤ) (hs : s ∈ T) :
      U s ⊆ A ∧ U s ⊆ graphAnchors A s (v s) ∧ (U s).card = ((C s)∩(C (v s))).card :=
    sparse_common_anchors A C s (v s) (inh s hs) (inX (v s)
      (hrows (mem_inter.mp (hv s hs).1).1))
  have p0 : 0 < rho^2/2 := by positivity
  have p1 : rho^2/2 ≤ 1 := by nlinarith
  obtain ⟨H,_,hHCard,hHits⟩ := finite_hitting_set_log A T U (rho^2/2) p0 p1 hA hT
    (fun s hs => (hU s hs).1) (by
      intro s hs
      rw [(hU s hs).2.2]
      have hh := good s hs (v s) (mem_inter.mp (hv s hs).1).2
      linarith only [hh])
  obtain ⟨B,hBA,hBCard,hcover⟩ := graph_cover_from_anchor_hits A T rows diffs H v d
    (fun s hs => ⟨(mem_inter.mp (hv s hs).1).1,(hv s hs).2,by dsimp [d]; omega⟩)
    (by intro s hs; obtain ⟨x,hx,hu⟩ := hHits s hs; exact ⟨x,hx,(hU s hs).2.1 hu⟩)
  exact ⟨B,hBA,hBCard.trans (Nat.mul_le_mul hHCard (Nat.add_le_add hrowsCard hdiffsCard)),hcover⟩

end PSCC


namespace PSCC
open Finset

/-- Cover all sparse-repair targets by iterating the common-anchor round on
the high-degree subset supplied by the common-representation second moment. -/
theorem sparse_repair_cover_finite (A F E : Family) (C : ℤ → Family)
    (rho : ℝ) (rho0 : 0 < rho) (rho1 : rho ≤ 1) (hA : A.Nonempty)
    (inside : ∀ s ∈ F, C s ⊆ partners A s)
    (large : ∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card)
    (diffSub : ∀ s ∈ F, ∀ t ∈ F,
      rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C t)).card:ℝ) → s-t ∈ E)
    (k b base steps : ℕ) (hbase : 0 < base) (hb : 0 < b)
    (baseRows : ((k*b:ℕ):ℝ) ≤ (rho^2/8)*(base:ℝ))
    (pDiff : ℝ) (hd0 : 0 < pDiff) (hd1 : pDiff ≤ 1)
    (diffDensity : pDiff*E.card ≤ (k:ℝ))
    (rowBudget : ⌈(Real.log F.card+1)/(rho^2/8)⌉₊ ≤ b)
    (rounds : (1-rho^2/4)^steps*F.card < 1) :
    ∃ B ⊆ A, B.card ≤ steps *
      (2*base + ⌈(Real.log F.card+1)/(rho^2/2)⌉₊ *
        (k*b+⌈(Real.log F.card+1)/pDiff⌉₊)) ∧ ∀ s ∈ F, CoversSum B s := by
  classical
  let θ := rho^2/4
  let α := 1-θ
  have α0 : 0 ≤ α := by dsimp [α,θ]; nlinarith
  have rep (s : ℤ) (hs : s ∈ F) : CoversSum A s := by
    have hc : (0:ℝ) < (C s).card :=
      (mul_pos rho0 (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le (large s hs)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hc)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp (inside s hs hx)
    exact ⟨x,hx1,s-x,hx2,by omega⟩
  apply graph_iterate_fraction_cover_all A F _ α α0 steps rounds
  intro X hX
  by_cases sm : X.card < base
  · obtain ⟨B,hB,_,cb,cov⟩ := repair_uncovered A X ∅ (empty_subset _) (fun s hs => rep s (hX hs))
    have cap : B.card ≤ 2*base := by
      have hh := card_le_card (filter_subset (fun s => ¬CoversSum ∅ s) X)
      simp only [card_empty,zero_add] at cb
      exact cb.trans (Nat.mul_le_mul_left 2 (hh.trans sm.le))
    exact ⟨B,hB,∅,empty_subset _,cap.trans (Nat.le_add_right _ _),
      by simp [mul_nonneg α0],fun s hs => cov s (mem_sdiff.mp hs).1⟩
  have xb : (base:ℝ) ≤ X.card := Nat.cast_le.mpr (le_of_not_gt sm)
  have xp : (0:ℝ) < X.card := (Nat.cast_pos.mpr hbase).trans_le xb
  have hXp : X.Nonempty := card_pos.mp (Nat.cast_pos.mp xp)
  let N (s : ℤ) := X.filter (fun t => rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C t)).card:ℝ))
  let H := X.filter (fun s => θ*(X.card:ℝ) ≤ (N s).card)
  have high : θ*(X.card:ℝ) ≤ (H.card:ℝ) :=
    sparse_repair_dense_rows A X C rho hA hXp rho0.le
      (fun s hs => (inside s (hX hs)).trans (filter_subset _ _)) (fun s hs => large s (hX hs))
  have θ0 : 0 < θ := by dsimp [θ]; positivity
  have hp : H.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos θ0 xp).trans_le high))
  have ep : E.Nonempty := by
    obtain ⟨s,hs⟩ := hp
    have hdeg := (mem_filter.mp hs).2
    have pos := (mul_pos θ0 xp).trans_le hdeg
    obtain ⟨v,hv⟩ := card_pos.mp (Nat.cast_pos.mp pos)
    exact ⟨s-v,diffSub s (hX (mem_filter.mp hs).1) v (hX (mem_filter.mp hv).1) (mem_filter.mp hv).2⟩
  have capLog (p : ℝ) (h : 0 < p) :
      ⌈(Real.log H.card+1)/p⌉₊ ≤ ⌈(Real.log F.card+1)/p⌉₊ := by
    have cp : (0:ℝ) < H.card := Nat.cast_pos.mpr (card_pos.mpr hp)
    refine Nat.ceil_mono (div_le_div_of_nonneg_right (add_le_add_right
      (Real.log_le_log cp (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans hX)))) _) h.le)
  let pRow := rho^2/8
  have hp0 : 0 < pRow := by dsimp [pRow]; positivity
  have hp1 : pRow ≤ 1 := by dsimp [pRow]; nlinarith
  obtain ⟨B,hB,bc,cover⟩ := sparse_repair_round_finite A H X E N C rho rho0 rho1 k b hb
    pRow pDiff hp0 hp1 hd0 hd1 hA hXp hp ep
    (fun s hs => inside s (hX (mem_filter.mp hs).1)) (fun v hv => inside v (hX hv))
    (fun _ _ => filter_subset _ _)
    ((capLog pRow hp0).trans rowBudget) (by
      intro s hs
      have row := (mem_filter.mp hs).2
      have hh := baseRows.trans (mul_le_mul_of_nonneg_left xb hp0.le)
      change ((k*b:ℕ):ℝ) ≤ pRow*(X.card:ℝ) at hh
      have e : θ*(X.card:ℝ) = pRow*X.card + pRow*X.card := by dsimp [θ,pRow]; ring
      rw [e] at row
      exact (add_le_add_left hh _).trans row)
    (fun s hs v hv => diffSub s (hX (mem_filter.mp hs).1) v (hX (mem_filter.mp hv).1) (mem_filter.mp hv).2)
    (fun _ _ _ hv => (mem_filter.mp hv).2) diffDensity
  have size := bc.trans (Nat.mul_le_mul (capLog (rho^2/2) (by positivity))
    (Nat.add_le_add_left (capLog pDiff hd0) _))
  have rem : ((X\H).card:ℝ) ≤ α*X.card := by
    rw [card_sdiff (filter_subset _ _), Nat.cast_sub (card_le_card (filter_subset _ _))]
    dsimp [α]
    convert sub_le_sub_left high (X.card:ℝ) using 1
    ring
  refine ⟨B,hB,X\H,sdiff_subset,size.trans (Nat.le_add_left _ _),rem,?_⟩
  intro s hs
  have h : s ∈ H := by
    by_cases hn : s ∈ H
    · exact hn
    · exact False.elim ((mem_sdiff.mp hs).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hs).1,hn⟩))
  exact cover s h

end PSCC


namespace PSCC
open Finset Filter

private theorem sparse_family_log (A F : Family) (C : ℤ → Family) (rho : ℝ)
    (hA : A.Nonempty) (rho0 : 0 < rho) (hF : F.Nonempty)
    (inside : ∀ s ∈ F, C s ⊆ partners A s)
    (large : ∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card)
    (hL : 1 ≤ Real.log A.card) :
    Real.log F.card+1 ≤ 3*Real.log A.card := by
  let sumA := (A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)
  have h : F ⊆ sumA := by
    intro s hs
    have hc : (0:ℝ) < (C s).card :=
      (mul_pos rho0 (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le (large s hs)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hc)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp (inside s hs hx)
    exact mem_image.mpr ⟨(x,s-x),mem_product.mpr ⟨hx1,hx2⟩,by dsimp; omega⟩
  have hc : (F.card:ℝ) ≤ (A.card:ℝ)^2 := by
    rw [sq]
    exact_mod_cast (card_le_card h).trans (card_image_le.trans_eq (card_product A A))
  have hp : (0:ℝ) < F.card := by exact_mod_cast card_pos.mpr hF
  have he := Real.log_le_log hp hc
  rw [Real.log_pow] at he
  norm_num at he
  linarith

set_option maxHeartbeats 1000000 in
/-- Fixed-density sparse repair in §4 with the tighter deterministic
logarithmic cost obtained by taking r = √n / (log n)^(b/2). -/
theorem sparse_repair_cover_asymptotic (bExp : ℕ) (rho : ℝ)
    (rho0 : 0 < rho) (rho1 : rho ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (A F E : Family) (C : ℤ → Family),
      A.card = n →
      (∀ s ∈ F, C s ⊆ partners A s) →
      (∀ s ∈ F, rho*(A.card : ℝ) ≤ (C s).card) →
      (∀ s ∈ F, ∀ t ∈ F,
        rho^2*(A.card:ℝ)/2 ≤ (((C s)∩(C t)).card:ℝ) → s-t ∈ E) →
      (E.card:ℝ) ≤ (n:ℝ)/(Real.log n)^bExp →
      ∃ V ⊆ A, ((V.card : ℝ) ≤ K * (Real.exp (Real.log n/2) /
        (Real.log n)^((bExp:ℝ)/2) * (Real.log n)^3)) ∧ ∀ s ∈ F, CoversSum V s := by
  let I := 1/rho^2
  let D : ℝ := 3
  let δ := 2*rho^2
  have hI : 1 ≤ I := by
    dsimp [I]
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith
  have hi : 0 < I := by linarith
  have hD : 1 ≤ D := by norm_num [D]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let c := 2*(16*I*(8*I*D+1)+1) + (4*D/δ+1)*(2*(8*I*D+1)+(3*D+1))
  have hc : 0 < c := by dsimp [c,D]; positivity
  have hd : 0 < D := by norm_num [D]
  refine ⟨(4*I*D+1)*c, by positivity, ?_⟩
  have hlim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL1 := hlim.eventually (eventually_ge_atTop (1:ℝ))
  have hr1 := hlim.eventually ((tendsto_exp_mul_div_rpow_atTop ((bExp:ℝ)/2) (1/2)
    (by norm_num)).eventually_ge_atTop 1)
  filter_upwards [hL1,hr1,eventually_ge_atTop (1:ℕ)] with n hL hrRaw hn A F E C hAn inside large diffSub hE
  let L : ℝ := Real.log n
  let r := Real.exp (L/2)/L^((bExp:ℝ)/2)
  let k : ℕ := ⌈r⌉₊
  let b : ℕ := ⌈8*I*D*L⌉₊
  let base : ℕ := ⌈8*I*((k*b:ℕ):ℝ)⌉₊
  let steps : ℕ := ⌈4*I*D*L⌉₊
  let pD : ℝ := min 1 ((k:ℝ)/(E.card+1))
  have hA : A.Nonempty := card_pos.mp (by omega)
  change 1 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hr : 1 ≤ r := by simpa only [one_div_mul_eq_div] using hrRaw
  have hN0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (1:ℝ) ≤ k := hr.trans (Nat.le_ceil _)
  have hb : (1:ℝ) ≤ b := by
    refine le_trans ?_ (Nat.le_ceil _)
    have hID : (1:ℝ) ≤ I*D := one_le_mul_of_one_le_of_one_le hI hD
    have hIDL := one_le_mul_of_one_le_of_one_le hID hL
    nlinarith only [hIDL]
  have hbNat : 0 < b := Nat.cast_pos.mp (by linarith : 0 < (b:ℝ))
  have hbase : 0 < base := by
    have hh : 8*I*((k*b:ℕ):ℝ) ≤ (base:ℝ) := Nat.le_ceil _
    have hk0 : 0 < (k:ℝ) := by linarith
    have hb0 : 0 < (b:ℝ) := by linarith
    exact Nat.cast_pos.mp ((show 0 < 8*I*((k*b:ℕ):ℝ) by positivity).trans_le hh)
  have hIeq : 1/(8*I) = rho^2/8 := by dsimp [I]; field_simp [rho0.ne']
  have hIeq' : 1/(4*I) = rho^2/4 := by dsimp [I]; field_simp [rho0.ne']
  have hbaseRows : ((k*b:ℕ):ℝ) ≤ (rho^2/8)*(base:ℝ) := by
    rw [← hIeq, one_div_mul_eq_div]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact Nat.le_ceil _
  have hpDp : 0 < pD := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have hpD1 : pD ≤ 1 := min_le_left _ _
  have hdensity : pD*E.card ≤ (k:ℝ) := by
    have hpDE : pD*((E.card:ℝ)+1) ≤ (k:ℝ) :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith only [hpDE,hpDp]
  have heq : r^2 = (n:ℝ)/L^bExp := by
    have hex : Real.exp (L/2)^2 = (n:ℝ) := by
      rw [pow_two, ← Real.exp_add, show L/2+L/2 = L by ring, Real.exp_log hN0]
    have hpow : (L^((bExp:ℝ)/2))^2 = L^bExp := by
      rw [← Real.rpow_two, ← Real.rpow_mul hLp.le, show ((bExp:ℝ)/2)*2 = bExp by ring, Real.rpow_natCast]
    dsimp [r]
    rw [div_pow, hex, hpow]
  have hrE : (E.card:ℝ) ≤ r^2 := by rw [heq]; exact hE
  by_cases hF : F.Nonempty
  · have hLog : Real.log F.card+1 ≤ D*L := by
      have hh := sparse_family_log A F C rho hA rho0 hF inside large (by rw [hAn]; exact hL)
      simpa only [hAn,D] using hh
    have hRow : ⌈(Real.log F.card+1)/(rho^2/8)⌉₊ ≤ b := by
      rw [← hIeq]
      apply Nat.ceil_mono
      rw [div_div_eq_mul_div, div_one]
      calc
        _ ≤ (D*L)*(8*I) := mul_le_mul_of_nonneg_right hLog (by positivity)
        _ = _ := by ring
    have hrounds : (1-rho^2/4)^steps*F.card < 1 := by
      rw [← hIeq']
      simpa only [steps, mul_assoc] using graph_num_rounds I (D*L) F.card hI
        (card_pos.mpr hF) hLog
    obtain ⟨V,hV,hcard,hcover⟩ :=
      sparse_repair_cover_finite A F E C rho rho0 rho1 hA inside large diffSub
        k b base steps hbase hbNat hbaseRows pD hpDp hpD1 hdensity hRow hrounds
    have hAnchor : δ/(4*(1:ℝ)) = rho^2/2 := by dsimp [δ]; ring
    have hcst := graph_round_cost_bound r L 1 I D δ hr hL le_rfl hI hD hδ F.card E.card
      (card_pos.mpr hF) hLog hrE
    dsimp only at hcst
    rw [hAnchor, mul_one] at hcst
    change ((2*base + ⌈(Real.log F.card+1)/(rho^2/2)⌉₊ *
      (k*b+⌈(Real.log F.card+1)/pD⌉₊) : ℕ) : ℝ) ≤ c*(r*L*L) at hcst
    have hsteps : ((steps:ℕ):ℝ) ≤ (4*I*D+1)*L :=
      (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
    refine ⟨V,hV,(Nat.cast_le.mpr hcard).trans ?_, hcover⟩
    rw [Nat.cast_mul]
    refine (mul_le_mul hsteps hcst (by positivity) (by positivity)).trans_eq ?_
    change ((4*I*D+1)*L)*(c*(r*L*L)) = ((4*I*D+1)*c)*(r*L^3)
    ring
  · refine ⟨∅,empty_subset _,?_,?_⟩
    · simp only [card_empty, Nat.cast_zero]
      change (0:ℝ) ≤ ((4*I*D+1)*c)*(r*L^3)
      have hr0 : 0 ≤ r := by linarith
      positivity
    · simp [Finset.not_nonempty_iff_eq_empty.mp hF]

end PSCC

