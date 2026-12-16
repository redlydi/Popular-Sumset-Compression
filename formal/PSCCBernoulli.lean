import PSCCRepair
import Mathlib.Algebra.BigOperators.Ring.Finset

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
namespace PSCC
open Finset

/-- Left representatives of reflection-orbits of the ordered partners of s.
The orbit has one element exactly on the diagonal. -/
def unorderedPartners (A : Family) (s : ℤ) := (partners A s).filter fun x => x ≤ s-x

def partnerBlock (s a : ℤ) : Family := {a,s-a}

theorem unordered_partners_half (A : Family) (s : ℤ) :
    (partners A s).card ≤ 2*(unorderedPartners A s).card := by
  let L := unorderedPartners A s
  have hh : partners A s ⊆ L ∪ L.image (fun x => s-x) := by
    intro x hx
    by_cases h : x ≤ s-x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · apply mem_union_right
      refine mem_image.mpr ⟨s-x,?_ , sub_sub_cancel s x⟩
      rcases mem_filter.mp hx with ⟨ha,hb⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hb,by rwa [sub_sub_cancel]⟩,by omega⟩
  rw [two_mul]
  exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem unordered_partner_block_subset (A : Family) (s a : ℤ)
    (ha : a ∈ unorderedPartners A s) : partnerBlock s a ⊆ A := by
  obtain ⟨hp,_⟩ := mem_filter.mp ha
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact insert_subset h1 (singleton_subset_iff.mpr h2)

theorem unordered_partner_disjoint (A : Family) (s a b : ℤ)
    (ha : a ∈ unorderedPartners A s) (hb : b ∈ unorderedPartners A s) (hne : a ≠ b) :
    Disjoint (partnerBlock s a) (partnerBlock s b) := by
  refine disjoint_left.mpr ?_
  intro x hx hy
  have ha' := (mem_filter.mp ha).2
  have hb' := (mem_filter.mp hb).2
  simp only [partnerBlock, mem_insert, mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> apply hne <;> omega

theorem partner_block_card_bounds (s a : ℤ) :
    1 ≤ (partnerBlock s a).card ∧ (partnerBlock s a).card ≤ 2 := by
  constructor
  · exact card_pos.mpr ⟨a,mem_insert_self _ _⟩
  · exact card_le_two

theorem partner_block_hit {B : Family} {s a : ℤ}
    (h : partnerBlock s a ⊆ B) : CoversSum B s := by
  exact ⟨a,h (mem_insert_self _ _),s-a,h (mem_insert_of_mem (mem_singleton_self _)),by omega⟩

end PSCC


namespace PSCC
open Finset

def bernCoeff (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def bernWeight {ι : Type*} [Fintype ι] (p : ℝ) (f : ι → Bool) : ℝ :=
  ∏ i, bernCoeff p (f i)

theorem bernCoeff_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) :
    0 ≤ bernCoeff p b := by cases b <;> simp [bernCoeff, h0, h1]

theorem bernWeight_nonneg {ι : Type*} [Fintype ι] (p : ℝ) (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (f : ι → Bool) : 0 ≤ bernWeight p f :=
  prod_nonneg fun _ _ => bernCoeff_nonneg p h0 h1 _

theorem bernWeight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    (∑ f : ι → Bool, bernWeight p f) = 1 := by
  classical
  unfold bernWeight
  rw [← Fintype.prod_sum]
  have h : (∑ b : Bool, bernCoeff p b) = 1 := by
    simp [Fintype.sum_bool, bernCoeff]
  simp only [h, prod_const_one]

/-- Forcing all specified coordinates to be selected has mass p^|H|. -/
theorem bernWeight_forced {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (H : Finset ι) :
    (∑ f : ι → Bool, if ∀ i ∈ H, f i = true then bernWeight p f else 0) = p^H.card := by
  classical
  let w (i : ι) (b : Bool) := if i ∈ H ∧ b = false then 0 else bernCoeff p b
  have hw (f : ι → Bool) :
      (if ∀ i ∈ H, f i = true then bernWeight p f else 0) = ∏ i, w i (f i) := by
    split_ifs with h
    · unfold bernWeight
      apply prod_congr rfl
      intro i _
      unfold w
      split_ifs with hh
      · have absurdEq := (h i hh.1).symm.trans hh.2
        contradiction
      · rfl
    · push_neg at h
      obtain ⟨i,hi,hf⟩ := h
      have hh : f i = false := Bool.eq_false_iff.mpr hf
      symm
      exact prod_eq_zero (mem_univ i) (by simp [w,hi,hh])
  simp_rw [hw]
  rw [← Fintype.prod_sum]
  have h2 (i : ι) : (∑ b : Bool, w i b) = if i ∈ H then p else 1 := by
    by_cases h : i ∈ H <;> simp [w,h,Fintype.sum_bool,bernCoeff]
  simp_rw [h2]
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]

end PSCC


namespace PSCC
open Finset

/-- Failures on disjoint coordinate blocks factor exactly, including singleton
diagonal blocks. -/
theorem bernWeight_disjoint_miss {ι J : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (S : Finset J) (H : J → Finset ι)
    (disj : (S : Set J).PairwiseDisjoint H) :
    (∑ f : ι → Bool, if ∀ j ∈ S, ¬ (∀ i ∈ H j, f i = true) then bernWeight p f else 0)
      = ∏ j ∈ S, (1-p^(H j).card) := by
  classical
  let q (j : J) (f : ι → Bool) : ℝ :=
    if ∀ i ∈ H j, f i = true then -1 else 0
  have hp (f : ι → Bool) :
      (if ∀ j ∈ S, ¬ (∀ i ∈ H j, f i = true) then bernWeight p f else 0)
        = (∏ j ∈ S, (1+q j f))*bernWeight p f := by
    split_ifs with h
    · have eq : (∏ j ∈ S, (1+q j f)) = 1 := by
        apply prod_eq_one
        intro j hj
        simp [q,h j hj]
      rw [eq,one_mul]
    · push_neg at h
      obtain ⟨j,hj,hf⟩ := h
      have hz : 1+q j f = 0 := by simp only [q, if_pos hf]; norm_num
      rw [prod_eq_zero hj hz, zero_mul]
  have hq (f : ι → Bool) (R : Finset J) :
      (∏ j ∈ R, q j f) =
        if ∀ i ∈ R.biUnion H, f i = true then (-1:ℝ)^R.card else 0 := by
    split_ifs with h
    · rw [← prod_const]
      apply prod_congr rfl
      intro j hj
      simp only [q, if_pos (fun i hi => h i (mem_biUnion.mpr ⟨j,hj,hi⟩))]
    · push_neg at h
      obtain ⟨i,hi,hf⟩ := h
      obtain ⟨j,hj,hi⟩ := mem_biUnion.mp hi
      exact prod_eq_zero hj (if_neg (fun h => hf (h i hi)))
  simp_rw [hp, prod_one_add, sum_mul]
  rw [sum_comm]
  symm
  simp_rw [sub_eq_add_neg, prod_one_add]
  apply sum_congr rfl
  intro R hR
  have hRS : R ⊆ S := mem_powerset.mp hR
  have hd : (R : Set J).PairwiseDisjoint H := by
    intro i hi j hj hne
    exact disj (hRS hi) (hRS hj) hne
  have hf (f : ι → Bool) : (∏ j ∈ R, q j f) * bernWeight p f =
      (if ∀ i ∈ R.biUnion H, f i = true then bernWeight p f else 0)*(-1:ℝ)^R.card := by
    rw [hq]
    split_ifs <;> ring
  simp_rw [hf]
  rw [← sum_mul, bernWeight_forced, card_biUnion hd, ← prod_pow_eq_pow_sum]
  calc
    _ = ∏ j ∈ R, (-1:ℝ)*p^(H j).card := by simp
    _ = _ := by rw [prod_mul_distrib, prod_const, mul_comm]

end PSCC


namespace PSCC
open Finset

def bernSample (A : Family) (f : A → Bool) : Family :=
  (univ.filter (fun i : A => f i = true)).image Subtype.val

theorem bernSample_subset (A : Family) (f : A → Bool) : bernSample A f ⊆ A := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact i.property

theorem bernSample_expected_card (A : Family) (p : ℝ) :
    (∑ f : A → Bool, bernWeight p f * ((bernSample A f).card:ℝ)) = p*A.card := by
  classical
  have he (f : A → Bool) : ((bernSample A f).card : ℝ) =
      ∑ i : A, if f i = true then (1:ℝ) else 0 := by
    unfold bernSample
    rw [card_image_of_injective _ Subtype.val_injective, sum_boole]
  have hw (i : A) (f : A → Bool) :
      bernWeight p f * (if f i = true then (1:ℝ) else 0) =
        if ∀ j ∈ ({i}:Finset A), f j = true then bernWeight p f else 0 := by
    by_cases h : f i = true <;> simp [h]
  simp_rw [he, mul_sum, hw]
  rw [sum_comm]
  simp only [bernWeight_forced, card_singleton, pow_one, sum_const, card_univ, Fintype.card_coe,
    nsmul_eq_mul, mul_comm]

theorem bernSample_miss_bound (A : Family) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℤ) :
    (∑ f : A → Bool, bernWeight p f * missIndicator (bernSample A f) s) ≤
      (1-p^2)^(unorderedPartners A s).card := by
  classical
  let S := unorderedPartners A s
  let H (j : ℤ) := univ.filter (fun i : A => i.val ∈ partnerBlock s j)
  have hc (j : ℤ) (hj : j ∈ S) : (H j).image Subtype.val = partnerBlock s j := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    · intro hx
      exact mem_image.mpr ⟨⟨x, unordered_partner_block_subset A s j hj hx⟩,
        mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hcard (j : ℤ) (hj : j ∈ S) : (H j).card = (partnerBlock s j).card := by
    rw [← hc j hj, card_image_of_injective _ Subtype.val_injective]
  have hdis : (S : Set ℤ).PairwiseDisjoint H := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (unordered_partner_disjoint A s i j hi hj hne)
        (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hpoint (f : A → Bool) : bernWeight p f * missIndicator (bernSample A f) s ≤
      if ∀ j ∈ S, ¬ (∀ i ∈ H j, f i = true) then bernWeight p f else 0 := by
    unfold missIndicator
    by_cases hs : CoversSum (bernSample A f) s
    · rw [if_pos hs, mul_zero]
      split_ifs
      · exact bernWeight_nonneg p hp0 hp1 f
      · exact le_rfl
    · have hmiss : ∀ j ∈ S, ¬ (∀ i ∈ H j, f i = true) := by
        intro j hj hf
        apply hs
        apply partner_block_hit
        intro x hx
        rw [← hc j hj] at hx
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hf i hi⟩)
      rw [if_neg hs, if_pos hmiss, mul_one]
  have hh := sum_le_sum (fun (f : A → Bool) (_ : f ∈ (univ : Finset (A → Bool))) => hpoint f)
  refine hh.trans ?_
  rw [bernWeight_disjoint_miss p S H hdis, ← prod_const]
  apply prod_le_prod
  · intro j hj
    exact sub_nonneg.mpr (pow_le_one₀ hp0 hp1)
  · intro j hj
    apply sub_le_sub_left
    exact pow_le_pow_of_le_one hp0 hp1 ((hcard j hj).trans_le (partner_block_card_bounds s j).2)

end PSCC


namespace PSCC
open Finset

theorem bernoulli_cover_with_repair (A S : Family) (δ p : ℝ)
    (hA : A.Nonempty) (hδ : 0 < δ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (pop : ∀ s ∈ S, δ*A.card ≤ ((partners A s).card : ℝ)) :
    ∃ B ⊆ A, (B.card:ℝ) ≤ p*A.card + 2*S.card*Real.exp (-(p^2*(δ*A.card/2))) ∧
      ∀ s ∈ S, CoversSum B s := by
  classical
  apply randomized_cover_with_repair (univ : Finset (A → Bool)) (bernWeight p)
    A S (bernSample A) (p*A.card) (Real.exp (-(p^2*(δ*A.card/2))))
  · exact fun f _ => bernWeight_nonneg p hp0 hp1 f
  · exact bernWeight_sum p
  · exact fun f _ => bernSample_subset A f
  · intro s hs
    have hpos := (mul_pos hδ (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le (pop s hs)
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    exact ⟨x,hx1,s-x,hx2,by omega⟩
  · exact (bernSample_expected_card A p).le
  · intro s hs
    let k := (unorderedPartners A s).card
    have hh : (partners A s).card ≤ 2*k := unordered_partners_half A s
    have hh' : ((partners A s).card:ℝ) ≤ 2*k := by exact_mod_cast hh
    have hpop := pop s hs
    have hk : δ*A.card/2 ≤ (k:ℝ) := by linarith
    have hz : 0 ≤ 1-p^2 := sub_nonneg.mpr (pow_le_one₀ hp0 hp1)
    have hex : 1-p^2 ≤ Real.exp (-(p^2)) := by linarith [Real.add_one_le_exp (-(p^2))]
    change (∑ f : A → Bool, bernWeight p f * missIndicator (bernSample A f) s) ≤ _
    calc
      _ ≤ (1-p^2)^k := bernSample_miss_bound A p hp0 hp1 s
      _ ≤ (Real.exp (-(p^2)))^k := pow_le_pow_left₀ hz hex _
      _ = Real.exp (-(p^2*(k:ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg p)])

end PSCC


namespace PSCC
open Finset

set_option maxHeartbeats 600000 in
theorem bernoulli_small_threshold (A : Family) (hA : A.Nonempty) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (small : Real.log A.card * δ^9 ≤ 1) :
    ∃ B ⊆ A, ((B.card:ℝ) ≤ 6*(δ^5)⁻¹*Real.sqrt A.card) ∧ Covers A B δ := by
  classical
  let n : ℝ := A.card
  let L := Real.log n
  let p := Real.sqrt (12*L/(δ*n))
  let K := (δ^5)⁻¹*Real.sqrt n
  let S := ((A ×ˢ A).image (fun x : ℤ × ℤ => x.1+x.2)).filter
    (fun s => δ*n ≤ ((partners A s).card:ℝ))
  have hn1 : 1 ≤ n := by
    change (1:ℝ) ≤ (A.card:ℝ)
    exact_mod_cast (card_pos.mpr hA : 1 ≤ A.card)
  have hn : 0 < n := by linarith
  have hL : 0 ≤ L := Real.log_nonneg hn1
  have hnp : 0 < δ*n := mul_pos hδ hn
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hpsq : p^2 = 12*L/(δ*n) := Real.sq_sqrt (by positivity)
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hK : 1 ≤ K := by
    have hh : δ^5 ≤ 1 := pow_le_one₀ hδ.le hδ1
    have hi : 1 ≤ (δ^5)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ (pow_pos hδ _)).mpr (by simpa using hh)
    exact one_le_mul_of_one_le_of_one_le hi (by simpa using Real.sqrt_le_sqrt hn1)
  have hpK : p*n ≤ 4*K := by
    apply (sq_le_sq₀ (mul_nonneg hp0 hn.le) (by positivity)).mp
    have hb := mul_le_mul_of_nonneg_left (small_threshold_budget δ L hδ small)
      (show 0 ≤ 12*n by positivity)
    have hpn : (p*n)^2 = (12*n)*(L/δ) := by
      rw [mul_pow, hpsq]
      field_simp [hδ.ne',hn.ne'];
      ring
    have hKn : (4*K)^2 = (16*n)*((δ^5)⁻¹)^2 := by
      dsimp [K]
      rw [mul_pow, mul_pow, Real.sq_sqrt hn.le]
      ring
    rw [hpn,hKn]
    refine hb.trans ?_
    have h0 := mul_le_mul_of_nonneg_right hn.le (sq_nonneg ((δ^5)⁻¹ : ℝ))
    nlinarith only [h0]
  have target (s : ℤ) (hs : δ*n ≤ ((partners A s).card:ℝ)) : s ∈ S := by
    have hh : (0:ℝ) < ((partners A s).card:ℝ) := hnp.trans_le hs
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
    obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,s-x), mem_product.mpr ⟨hx1,hx2⟩,by dsimp; omega⟩,hs⟩
  by_cases hp : p ≤ 1
  · have hsC : (S.card:ℝ) ≤ n^2 := by
      rw [sq]
      have hh : S.card ≤ A.card*A.card :=
        (card_filter_le _ _).trans (card_image_le.trans_eq (card_product A A))
      change (S.card:ℝ) ≤ (A.card:ℝ)*(A.card:ℝ)
      exact_mod_cast hh
    obtain ⟨B,hB,hc,hcover⟩ := bernoulli_cover_with_repair A S δ p hA hδ hp0 hp
      (fun s hs => (mem_filter.mp hs).2)
    have he : -(p^2*(δ*n/2)) = -6*L := by
      rw [hpsq]
      field_simp [hδ.ne',hn.ne'];
      ring
    have hex : Real.exp (-6*L) = (n^6)⁻¹ := by
      rw [show -6*L = -( (6:ℕ)*L) by norm_num,Real.exp_neg,Real.exp_nat_mul, Real.exp_log hn]
    have hn6 : n^2 ≤ n^6 := pow_le_pow_right₀ hn1 (by norm_num)
    have hrem : 2*S.card*Real.exp (-(p^2*(δ*n/2))) ≤ 2 := by
      rw [he,hex, ← div_eq_mul_inv]
      apply (div_le_iff₀ (pow_pos hn _)).mpr
      linarith only [hsC,hn6]
    refine ⟨B,hB,?_ ,fun s hs => hcover s (target s hs)⟩
    rw [mul_assoc]
    change (B.card:ℝ) ≤ 6*K
    change (B.card:ℝ) ≤ p*n + 2*S.card*Real.exp (-(p^2*(δ*n/2))) at hc
    linarith only [hc,hpK,hrem,hK]
  · have hN : n ≤ p*n := by
      have hh := mul_le_mul_of_nonneg_right (le_of_not_ge hp) hn.le
      simpa using hh
    refine ⟨A,Subset.rfl,?_ ,?_⟩
    · rw [mul_assoc]
      change n ≤ 6*K
      linarith only [hN,hpK,hK]
    · intro s hs
      have hh : (0:ℝ) < ((partners A s).card:ℝ) := hnp.trans_le hs
      obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp hh)
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      exact ⟨x,hx1,s-x,hx2,by omega⟩

end PSCC

