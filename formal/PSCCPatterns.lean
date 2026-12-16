import PSCC
import Mathlib.Data.Complex.Exponential

namespace PSCC
open Finset

/-- Thin incidences can be concentrated on at most one eighth of centres. -/
theorem prune_centres (C Z D : Family) (n eta rho : ℝ)
    (hn : 0 < n) (he : 0 < eta) (hr : 0 ≤ rho)
    (hd : ∀ c ∈ C, ∀ z ∈ Z, c-z ∈ D)
    (budget : (D.card : ℝ) * rho ≤ eta * n / 16) :
    ∃ X' ⊆ Z, (7/8:ℝ) * Z.card ≤ X'.card ∧
      ∀ z ∈ X', (((C.filter fun c =>
        ((placements C Z (c-z)).card : ℝ) < rho*Z.card).card : ℝ)) ≤ eta*n/2 := by
  classical
  let thin (z : ℤ) := (C.filter fun c =>
    ((placements C Z (c-z)).card : ℝ) < rho*Z.card).card
  let bad := Z.filter fun z => eta*n/2 < (thin z : ℝ)
  let good := Z.filter fun z => (thin z : ℝ) ≤ eta*n/2
  have zr : 0 ≤ rho*(Z.card : ℝ) := mul_nonneg hr (Nat.cast_nonneg _)
  have total : (∑ z ∈ Z, (thin z : ℝ)) ≤ (D.card : ℝ)*(rho*Z.card) := by
    have h := prune_mass C Z D (rho*Z.card) hd
    rw [max_eq_right zr] at h
    simpa only [sum_boole, thin] using h
  have h2 : (bad.card : ℝ)*(eta*n/2) ≤ (∑ z ∈ bad, (thin z : ℝ)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro z hz
    exact (mem_filter.mp hz).2.le
  have hb : (bad.card : ℝ) ≤ (Z.card : ℝ)/8 := by
    have ht := h2.trans ((sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) (fun z _ _ => Nat.cast_nonneg (thin z))).trans total)
    have hcap := mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) Z.card)
    apply le_of_mul_le_mul_right _ (show 0 < eta*n/2 by positivity)
    linarith only [ht, hcap, mul_assoc (D.card:ℝ) rho (Z.card:ℝ)]
  have cover : Z = good ∪ bad := by
    ext z
    by_cases hz : z ∈ Z
    · by_cases ht : (thin z : ℝ) ≤ eta*n/2
      · simp [good,bad,hz,ht]
      · simp [good,bad,hz,lt_of_not_ge ht]
    · simp [good,bad,hz]
  have hc : (Z.card : ℝ) ≤ (good.card : ℝ) + bad.card := by
    exact_mod_cast (show Z.card ≤ good.card+bad.card by rw [cover]; exact card_union_le _ _)
  exact ⟨good, filter_subset _ _, by linarith, fun z hz => (mem_filter.mp hz).2⟩

end PSCC
namespace PSCC
open Finset

/-- After pruning a centre, half of the source representations are transportable. -/
theorem thick_representations (C A Z : Family) (s z : ℤ) (n eta rho : ℝ)
    (pop : eta*n ≤ reps C A s)
    (few : ((C.filter fun c =>
      ((placements C Z (c-z)).card : ℝ) < rho*Z.card).card : ℝ) ≤ eta*n/2) :
    ∃ G : Family, eta*n/2 ≤ (G.card : ℝ) ∧
      ∀ c ∈ G, s-c ∈ A ∧ rho*Z.card ≤ ((placements C Z (c-z)).card : ℝ) := by
  classical
  let G := C.filter fun c => s-c ∈ A ∧ rho*Z.card ≤ ((placements C Z (c-z)).card : ℝ)
  let L := C.filter fun c => ((placements C Z (c-z)).card : ℝ) < rho*Z.card
  have sub : (C.filter fun c => s-c ∈ A) ⊆ G ∪ L := by
    intro c hc
    obtain ⟨hc,ha⟩ := mem_filter.mp hc
    by_cases h : rho*Z.card ≤ ((placements C Z (c-z)).card : ℝ)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,ha,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,lt_of_not_ge h⟩)
  have hc : reps C A s ≤ (G.card : ℝ) + L.card := by
    unfold reps
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  exact ⟨G, by linarith only [pop, hc, few], fun c hc => (mem_filter.mp hc).2⟩

end PSCC
namespace PSCC
open Finset

/-- Distinct failing differences at a fixed centre map injectively into the
    failed popular sums counted by the pattern cost. -/
theorem failed_incidence_le_cost (C A X D F Y : Family) {k : ℕ}
    (T : Fin k → ↥D) (n lam : ℝ)
    (hy : ∀ y ∈ Y, ∀ i, y-(T i).val ∉ A)
    (hF : ∀ y ∈ Y, ∀ z ∈ fibre C X D T,
      lam*n ≤ reps C A (y+z) → y+z ∈ F) :
    (∑ z ∈ fibre C X D T, ∑ y ∈ Y,
      if lam*n ≤ reps C A (y+z) then (1:ℝ) else 0) ≤ cost C A X D F T := by
  classical
  unfold cost
  conv_rhs => rw [sum_comm]
  rw [← Finset.sum_coe_sort]
  apply sum_le_sum
  intro z _
  rw [sum_boole, sum_boole]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun y => y+z.val) ?_ ?_
  · intro y hm
    obtain ⟨hyY,hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hF y hyY z.val z.property hp, fun i => by
      change y+z.val-z.val-(T i).val ∉ A
      rw [add_sub_cancel_right]
      exact hy y hyY i⟩
  · intro y _ y' _ eq
    dsimp at eq
    omega

end PSCC
namespace PSCC
open Finset

/-- Bad differences after pruning, with the original fibre retained in the
    averaging. This is the deterministic transfer step of Lemma 3. -/
theorem pruned_failure_bound (C A X D F S X' : Family) {k : ℕ}
    (T : Fin k → ↥D) (n eta rho lam B : ℝ)
    (hn : 0 < n) (hr : 0 ≤ rho) (hl : 0 < lam)
    (hrel : lam = rho*eta/4)
    (hz : (fibre C X D T).Nonempty) (hc : (C.card : ℝ) ≤ n)
    (pop : ∀ s ∈ S, eta*n ≤ reps C A s)
    (few : ∀ z ∈ X', ((C.filter fun c =>
      ((placements C (fibre C X D T) (c-z)).card : ℝ) <
        rho*(fibre C X D T).card).card : ℝ) ≤ eta*n/2)
    (hF : ∀ s : ℤ, lam*n ≤ reps C A s → s ∈ F)
    (bound : cost C A X D F T ≤ B*(fibre C X D T).card) :
    (((diff S X').filter fun y => ∀ i, y-(T i).val ∉ A).card : ℝ) ≤ B/lam := by
  classical
  let Z := fibre C X D T
  let Y := (diff S X').filter fun y => ∀ i, y-(T i).val ∉ A
  change (Y.card : ℝ) ≤ B/lam
  have good : ∀ y ∈ Y, ∃ s z : ℤ, ∃ G : Family, s-z = y ∧
      2*lam*n*Z.card ≤ (G.card : ℝ)*(rho*Z.card) ∧
      ∀ c ∈ G, s-c ∈ A ∧ rho*Z.card ≤ ((placements C Z (c-z)).card : ℝ) := by
    intro y hy
    obtain ⟨s, hs, hdiff⟩ := mem_biUnion.mp (mem_filter.mp hy).1
    obtain ⟨z, hzx, rfl⟩ := mem_image.mp hdiff
    obtain ⟨G, hG, hw⟩ := thick_representations C A Z s z n eta rho (pop s hs) (few z hzx)
    refine ⟨s, z, G, rfl, ?_, hw⟩
    calc
      _ = (eta*n/2)*(rho*Z.card) := by rw [hrel]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hG (mul_nonneg hr (Nat.cast_nonneg _))
  refine bad_difference_bound C A Z Y n lam (rho*Z.card) B hn hl hz hc good ?_
  exact (failed_incidence_le_cost C A X D F Y T n lam
    (fun y hy => (mem_filter.mp hy).2) (fun y _ z _ h => hF (y+z) h)).trans bound

end PSCC
namespace PSCC
open Finset

/-- Finite pattern lemma in terms of the exact probability bound supplied
    by the representation count. No randomness is needed at this step. -/
theorem select_pruned_pattern (C A X D F S : Family) (k : ℕ)
    (n eta rho lam m b : ℝ)
    (hn : 0 < n) (he : 0 < eta) (hr : 0 ≤ rho) (hl : 0 < lam)
    (hrel : lam = rho*eta/4)
    (hx : X.Nonempty) (hC : C.Nonempty) (hc : (C.card : ℝ) ≤ n)
    (hm : 0 < m) (hb : 0 ≤ b)
    (hd : ∀ a ∈ C, ∀ x ∈ X, a-x ∈ D)
    (budget : (D.card : ℝ)*rho ≤ eta*n/16)
    (hsize : (D.card : ℝ)^k*m ≤ X.card*(C.card : ℝ)^k/4)
    (havg : (∑ s ∈ F, ((missing C A s).card : ℝ)^k) ≤ b*(C.card : ℝ)^k)
    (pop : ∀ s ∈ S, eta*n ≤ reps C A s)
    (hF : ∀ s : ℤ, lam*n ≤ reps C A s → s ∈ F) :
    ∃ (T : Fin k → ↥D) (X' : Family), X' ⊆ fibre C X D T ∧
      (7/8:ℝ)*m ≤ X'.card ∧
      (((diff S X').filter fun y => ∀ i, y-(T i).val ∉ A).card : ℝ) ≤ 4*b/lam := by
  obtain ⟨T, hmT, hbT⟩ := select_pattern C A X D F k hd hx hC m b hm.le hb hsize havg
  let Z := fibre C X D T
  have hz : Z.Nonempty := by
    apply card_pos.mp
    exact_mod_cast hm.trans_le hmT
  have hzX : Z ⊆ X := filter_subset _ _
  obtain ⟨X', hsub, hcard, hprune⟩ := prune_centres C Z D n eta rho hn he hr
    (fun c hC z hz => hd c hC z (hzX hz)) budget
  refine ⟨T, X', hsub, (mul_le_mul_of_nonneg_left hmT (by norm_num)).trans hcard, ?_⟩
  exact pruned_failure_bound C A X D F S X' T n eta rho lam (4*b)
    hn hr hl hrel hz hc pop hprune hF hbT

end PSCC
namespace PSCC
open Finset

/-- Count mixed representations across targets by their original ordered pairs. -/
theorem sum_reps_le (C A F : Family) :
    (∑ s ∈ F, reps C A s) ≤ (C.card : ℝ)*A.card := by
  classical
  have pair (s : ℤ) :
      (C.filter fun x => s-x ∈ A).card =
      ((C ×ˢ A).filter fun p => p.1+p.2 = s).card := by
    apply card_bij (fun x _ => (x,s-x))
    · intro x hx
      obtain ⟨hC,hA⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hC,hA⟩, by dsimp; omega⟩
    · intro x _ y _ h
      exact congrArg Prod.fst h
    · rintro ⟨x,y⟩ hp
      obtain ⟨hmem,hs⟩ := mem_filter.mp hp
      obtain ⟨hC,hA⟩ := mem_product.mp hmem
      change x+y=s at hs
      have hy : s-x=y := by omega
      exact ⟨x,mem_filter.mpr ⟨hC,hy.symm ▸ hA⟩,Prod.ext rfl hy⟩
  have h : (∑ s ∈ F, (C.filter fun x => s-x ∈ A).card) ≤ C.card*A.card := by
    simp_rw [pair]
    rw [sum_card_fiberwise_eq_card_filter (C ×ˢ A) F (fun p => p.1+p.2), ← card_product]
    exact card_filter_le _ _
  unfold reps
  exact_mod_cast h

theorem missing_add_reps (C A : Family) (s : ℤ) :
    ((missing C A s).card : ℝ) + reps C A s = C.card := by
  classical
  unfold missing reps
  have h := filter_card_add_filter_neg_card_eq_card (s := C) (p := fun c => s-c ∈ A)
  rw [add_comm] at h
  exact_mod_cast h

/-- The exponentially small probability budget used to select the pattern. -/
theorem missing_pow_le (C A F : Family) (k : ℕ) (n lam : ℝ)
    (hn : 0 < n) (hl : 0 < lam)
    (hc : (C.card : ℝ) ≤ n) (ha : (A.card : ℝ) ≤ n)
    (hF : ∀ s ∈ F, lam*n ≤ reps C A s) :
    (∑ s ∈ F, ((missing C A s).card : ℝ)^k) ≤
      (n*Real.exp (-lam*(k:ℝ))/lam)*(C.card : ℝ)^k := by
  have mass : (F.card : ℝ)*(lam*n) ≤ (C.card : ℝ)*A.card := by
    calc
      _ = ∑ _s ∈ F, lam*n := by simp
      _ ≤ ∑ s ∈ F, reps C A s := sum_le_sum hF
      _ ≤ _ := sum_reps_le C A F
  have Fsize : (F.card : ℝ) ≤ n/lam := by
    apply le_of_mul_le_mul_right _ hn
    have le : (C.card : ℝ)*(A.card : ℝ) ≤ n*n :=
      mul_le_mul hc ha (Nat.cast_nonneg _) hn.le
    have hm : (F.card : ℝ)*lam ≤ n := by
      apply le_of_mul_le_mul_right _ hn
      simpa only [mul_assoc] using mass.trans le
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mpr hm) hn.le
  let e := Real.exp (-lam)
  have e0 : 0 ≤ e := (Real.exp_pos _).le
  have point (s : ℤ) (hs : s ∈ F) : ((missing C A s).card : ℝ)^k ≤
      Real.exp (-lam*(k:ℝ))*(C.card : ℝ)^k := by
    have lm : lam*(C.card : ℝ) ≤ reps C A s :=
      (mul_le_mul_of_nonneg_left hc hl.le).trans (hF s hs)
    have hmiss : ((missing C A s).card : ℝ) ≤ (1-lam)*(C.card : ℝ) := by
      linarith only [lm, missing_add_reps C A s]
    have hexp : 1-lam ≤ e := by
      dsimp [e]
      linarith only [Real.add_one_le_exp (-lam)]
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (missing C A s).card)
      (hmiss.trans (mul_le_mul_of_nonneg_right hexp (Nat.cast_nonneg _))) k
    rw [mul_pow, show e^k = Real.exp (-lam*(k:ℝ)) by
      dsimp [e]; rw [← Real.exp_nat_mul]; congr 1; ring] at hp
    exact hp
  have h0 : 0 ≤ Real.exp (-lam*(k:ℝ))*(C.card : ℝ)^k := by positivity
  calc
    _ ≤ ∑ _s ∈ F, Real.exp (-lam*(k:ℝ))*(C.card : ℝ)^k := sum_le_sum point
    _ = (F.card : ℝ)*(Real.exp (-lam*(k:ℝ))*(C.card : ℝ)^k) := by simp
    _ ≤ (n/lam)*(Real.exp (-lam*(k:ℝ))*(C.card : ℝ)^k) :=
      mul_le_mul_of_nonneg_right Fsize h0
    _ = _ := by ring

end PSCC
namespace PSCC
open Finset

/-- Lemma 3 of the PSCC paper, for any allowed family of candidate centres.
    The tuple is indexed; repeated offsets are permitted. -/
theorem paper_pattern_lemma (C A X D S : Family) (k : ℕ) (n K eta : ℝ)
    (hn : 0 < n) (hK : 1 ≤ K) (heta : 0 < eta)
    (ha : (A.card : ℝ) ≤ n) (hc : (C.card : ℝ) ≤ n)
    (hx : X.Nonempty) (hs : S.Nonempty)
    (hd : ∀ c ∈ C, ∀ x ∈ X, c-x ∈ D)
    (hD : (D.card : ℝ) ≤ K*n)
    (pop : ∀ s ∈ S, eta*n ≤ reps C A s) :
    let lam := eta/(16*K)*eta/4
    ∃ (T : Fin k → ↥D) (X' : Family),
      X' ⊆ X ∧ (∀ x ∈ X', ∀ i, x+(T i).val ∈ C) ∧
      (X.card : ℝ)*(eta/K)^k/8 ≤ X'.card ∧
      (((diff S X').filter fun y => ∀ i, y-(T i).val ∉ A).card : ℝ) ≤
        4*n*Real.exp (-lam*(k:ℝ))/lam^2 := by
  classical
  intro lam
  have Kp : 0 < K := zero_lt_one.trans_le hK
  let rho := eta/(16*K)
  have hr : 0 < rho := by dsimp [rho]; positivity
  have hl : 0 < lam := by change 0 < rho*eta/4; positivity
  have hrel : lam = rho*eta/4 := rfl
  obtain ⟨s, hs0⟩ := hs
  have high : eta*n ≤ C.card :=
    (pop s hs0).trans (Nat.cast_le.mpr (card_filter_le _ _))
  have Cne : C.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (mul_pos heta hn).trans_le high
  let F := ((C ×ˢ A).image fun p => p.1+p.2).filter fun s => lam*n ≤ reps C A s
  have Fgood : ∀ s ∈ F, lam*n ≤ reps C A s := fun s hs => (mem_filter.mp hs).2
  have Ffull (s : ℤ) (p : lam*n ≤ reps C A s) : s ∈ F := by
    have nonempty : (C.filter fun x => s-x ∈ A).Nonempty := by
      apply card_pos.mp
      have hp : (0 : ℝ) < reps C A s := (mul_pos hl hn).trans_le p
      unfold reps at hp
      exact_mod_cast hp
    obtain ⟨c, cm⟩ := nonempty
    obtain ⟨cc, ca⟩ := mem_filter.mp cm
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(c,s-c), mem_product.mpr ⟨cc,ca⟩,
      by dsimp; omega⟩, p⟩
  let m := (X.card : ℝ)*(eta/K)^k/4
  let b := n*Real.exp (-lam*(k:ℝ))/lam
  have hXpos : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
  have hm : 0 < m := by unfold m; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hbudget : (D.card : ℝ)*rho ≤ eta*n/16 := by
    refine (mul_le_mul_of_nonneg_right hD hr.le).trans_eq ?_
    dsimp [rho]; field_simp; ring
  have combined : (D.card : ℝ)*(eta/K) ≤ C.card := by
    refine ((mul_le_mul_of_nonneg_right hD (div_nonneg heta.le Kp.le)).trans_eq ?_).trans high
    field_simp; ring
  have powBound := pow_le_pow_left₀ (show 0 ≤ (D.card : ℝ)*(eta/K) by positivity) combined k
  have hsize : (D.card : ℝ)^k*m ≤ X.card*(C.card : ℝ)^k/4 := by
    unfold m
    calc
      _ = (X.card : ℝ)*((D.card : ℝ)*(eta/K))^k/4 := by rw [mul_pow]; ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left powBound hXpos.le) (by norm_num)
  obtain ⟨T, X', hsub, hcount, hbad⟩ := select_pruned_pattern C A X D F S k
    n eta rho lam m b hn heta hr.le hl hrel hx Cne hc hm hb hd hbudget hsize
    (missing_pow_le C A F k n lam hn hl hc ha Fgood) pop Ffull
  refine ⟨T, X', hsub.trans (filter_subset _ _),
    fun x hx' => (mem_filter.mp (hsub hx')).2, ?_, ?_⟩
  · have hm0 := hm.le
    have hhalf : (X.card : ℝ)*(eta/K)^k/8 = m/2 := by unfold m; ring
    rw [hhalf]
    linarith only [hcount, hm0]
  · have heq : 4*b/lam = 4*n*Real.exp (-lam*(k:ℝ))/lam^2 := by unfold b; ring
    exact heq ▸ hbad

end PSCC
