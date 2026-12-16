import PSCC
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace PSCC
open Finset
open scoped BigOperators

theorem finite_hitting_set {E T : Type*} [DecidableEq E] (X : Finset E)
    (S : Finset T) (D : T → Finset E) (k : ℕ)
    (budget : (∑ s ∈ S, (X \ D s).card ^ k) < X.card ^ k) :
    ∃ H ⊆ X, H.card ≤ k ∧ ∀ s ∈ S, ∃ a ∈ H, a ∈ D s := by
  classical
  let V := Fin k → ↥X
  let bad (s : T) : Finset V := univ.filter (fun f => ∀ i, (f i).val ∉ D s)
  have hcard (s : T) : (bad s).card = (X \ D s).card ^ k := by
    let e : {f : V // ∀ i, (f i).val ∉ D s} ≃ (Fin k → ↥(X \ D s)) :=
      { toFun := fun f i => ⟨(f.val i).val, mem_sdiff.mpr ⟨(f.val i).property, f.property i⟩⟩
        invFun := fun f => ⟨fun i => ⟨(f i).val,(mem_sdiff.mp (f i).property).1⟩,
          fun i => (mem_sdiff.mp (f i).property).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h := Fintype.card_congr e
    unfold V at h
    rw [Fintype.card_subtype,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at h
    exact h
  have huv : (univ : Finset V).card = X.card ^ k := by
    simp [V, Fintype.card_fun]
  have hless : (S.biUnion bad).card < (univ : Finset V).card := by
    apply card_biUnion_le.trans_lt
    rw [huv]
    simpa only [hcard] using budget
  have hsample : ∃ f : V, f ∉ S.biUnion bad := by
    by_contra! h
    have hle : (univ : Finset V) ⊆ S.biUnion bad := fun f _ => h f
    exact (not_le_of_gt hless) (card_le_card hle)
  obtain ⟨f,hf⟩ := hsample
  let H := (univ : Finset (Fin k)).image (fun i => (f i).val)
  refine ⟨H,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact (f i).property
  · exact card_image_le.trans_eq (by simp)
  · intro s hs
    have hf' : f ∉ bad s := fun hmem => hf (mem_biUnion.mpr ⟨s,hs,hmem⟩)
    have h : ¬ ∀ i, (f i).val ∉ D s := fun h => hf' (mem_filter.mpr ⟨mem_univ _,h⟩)
    push_neg at h
    obtain ⟨i,hi⟩ := h
    exact ⟨(f i).val,mem_image_of_mem _ (mem_univ i),hi⟩

theorem finite_hitting_set_density {E T : Type*} [DecidableEq E] (X : Finset E)
    (S : Finset T) (D : T → Finset E) (k : ℕ) (p : ℝ)
    (_hp : p ≤ 1) (hne : X.Nonempty)
    (sub : ∀ s ∈ S, D s ⊆ X)
    (dense : ∀ s ∈ S, p * X.card ≤ ((D s).card : ℝ))
    (small : (S.card : ℝ) * (1-p)^k < 1) :
    ∃ H ⊆ X, H.card ≤ k ∧ ∀ s ∈ S, ∃ a ∈ H, a ∈ D s := by
  apply finite_hitting_set X S D k
  have hx : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hne
  have hS : ∀ s ∈ S, ((X \ D s).card : ℝ) ≤ (1-p) * X.card := by
    intro s hs
    have he : (((X \ D s).card + (D s).card : ℕ) : ℝ) = X.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (sub s hs)
    push_cast at he
    linarith [dense s hs]
  have hreal : ((∑ s ∈ S, (X \ D s).card ^ k : ℕ) : ℝ) < ((X.card ^ k : ℕ) : ℝ) := by
    push_cast
    calc
      _ ≤ ∑ _s ∈ S, ((1-p) * (X.card : ℝ))^k :=
        sum_le_sum (fun s hs => pow_le_pow_left₀ (Nat.cast_nonneg _) (hS s hs) k)
      _ = ((S.card : ℝ) * (1-p)^k) * (X.card : ℝ)^k := by
        rw [sum_const,nsmul_eq_mul,mul_pow,mul_assoc]
      _ < _ := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right small (pow_pos hx k)
  exact_mod_cast hreal

theorem finite_hitting_set_log {E T : Type*} [DecidableEq E] (X : Finset E)
    (S : Finset T) (D : T → Finset E) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : X.Nonempty) (hSn : S.Nonempty)
    (sub : ∀ s ∈ S, D s ⊆ X)
    (dense : ∀ s ∈ S, p * X.card ≤ ((D s).card : ℝ)) :
    ∃ H ⊆ X, H.card ≤ ⌈(Real.log S.card + 1)/p⌉₊ ∧
      ∀ s ∈ S, ∃ a ∈ H, a ∈ D s := by
  let k := ⌈(Real.log S.card + 1)/p⌉₊
  apply finite_hitting_set_density X S D k p hp1 hX sub dense
  have hs : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hSn
  have hm : Real.log S.card + 1 ≤ (k : ℝ)*p :=
    (div_le_iff₀ hp0).mp (Nat.le_ceil _)
  have he : Real.log S.card + (k : ℝ)*(-p) < 0 := by
    rw [mul_neg]
    linarith
  have hpow : (1-p)^k ≤ Real.exp ((k : ℝ)*(-p)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hp1)
      (by simpa only [neg_add_eq_sub] using Real.add_one_le_exp (-p)) k
  calc
    _ ≤ (S.card : ℝ) * Real.exp ((k : ℝ)*(-p)) :=
      mul_le_mul_of_nonneg_left hpow hs.le
    _ = Real.exp (Real.log S.card + (k : ℝ)*(-p)) := by rw [Real.exp_add, Real.exp_log hs]
    _ < 1 := by
      simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr he

end PSCC

