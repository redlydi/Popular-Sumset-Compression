import PSCCFiniteHitting
namespace PSCC
open Finset
open scoped BigOperators

/-- Choose k disjoint hitting blocks, whenever each block can still be
found after deleting fewer than k blocks. Distinctness is automatic. -/
theorem finite_many_hits_of_residual {E T : Type*} [DecidableEq E] (X : Finset E)
    (S : Finset T) (D : T → Finset E) (k b : ℕ)
    (step : ∀ H ⊆ X, H.card < k*b →
      ∃ R ⊆ X \ H, R.card ≤ b ∧ ∀ s ∈ S, ∃ a ∈ R, a ∈ D s)
    (hb : 0 < b) :
    ∃ H ⊆ X, H.card ≤ k*b ∧ ∀ s ∈ S, k ≤ (H ∩ D s).card := by
  have aux : ∀ j ≤ k, ∃ H ⊆ X, H.card ≤ j*b ∧ ∀ s ∈ S, j ≤ (H ∩ D s).card := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨∅, empty_subset _, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨H,hHX,hcard,hits⟩ := ih (Nat.le_of_succ_le hj)
      have hlt : H.card < k*b :=
        hcard.trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_succ_le hj) hb)
      obtain ⟨R,hRX,hRcard,hRhit⟩ := step H hHX hlt
      have hr : R ⊆ X := fun a ha => (mem_sdiff.mp (hRX ha)).1
      refine ⟨H ∪ R, union_subset hHX hr, ?_, ?_⟩
      · exact (card_union_le _ _).trans ((Nat.add_le_add hcard hRcard).trans_eq (by ring))
      · intro s hs
        obtain ⟨a,haR,haD⟩ := hRhit s hs
        have haH : a ∉ H := (mem_sdiff.mp (hRX haR)).2
        have haI : a ∉ H ∩ D s := fun ha => haH (mem_inter.mp ha).1
        have hins : insert a (H ∩ D s) ⊆ (H ∪ R) ∩ D s := by
          intro z hz
          rcases mem_insert.mp hz with rfl | hz
          · exact mem_inter.mpr ⟨mem_union_right _ haR,haD⟩
          · obtain ⟨hzH,hzD⟩ := mem_inter.mp hz
            exact mem_inter.mpr ⟨mem_union_left _ hzH,hzD⟩
        calc
          j+1 ≤ (H ∩ D s).card+1 := Nat.succ_le_succ (hits s hs)
          _ = (insert a (H ∩ D s)).card := (card_insert_of_not_mem haI).symm
          _ ≤ _ := card_le_card hins
  exact aux k le_rfl

/-- Uniform robust row sampling: an allowance of k*b removed points
above the target density p suffices for k distinct hits in every list. -/
theorem finite_many_hits_log {E T : Type*} [DecidableEq E] (X : Finset E)
    (S : Finset T) (D : T → Finset E) (k b : ℕ) (p : ℝ)
    (hb : 0 < b) (hp0 : 0 < p) (hp1 : p ≤ 1) (hX : X.Nonempty) (hSn : S.Nonempty)
    (hblock : ⌈(Real.log S.card + 1)/p⌉₊ ≤ b)
    (sub : ∀ s ∈ S, D s ⊆ X)
    (densityBudget : ∀ s ∈ S, p * X.card + ((k*b : ℕ) : ℝ) ≤ ((D s).card : ℝ)) :
    ∃ H ⊆ X, H.card ≤ k*b ∧ ∀ s ∈ S, k ≤ (H ∩ D s).card := by
  apply finite_many_hits_of_residual X S D k b _ hb
  intro H _ hcard
  let X' := X \ H
  let D' := fun s => D s \ H
  have hdsub : ∀ s ∈ S, D' s ⊆ X' := by
    intro s hs x hx
    obtain ⟨hxd,hxh⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨sub s hs hxd,hxh⟩
  have hd : ∀ s ∈ S, p * X.card ≤ ((D' s).card : ℝ) := by
    intro s hs
    have hc : (H.card : ℝ) ≤ ((k*b : ℕ) : ℝ) := by exact_mod_cast hcard.le
    have hsd : ((D s).card : ℝ) ≤ ((D' s).card : ℝ) + H.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=D s) (t:=H))
    linarith [densityBudget s hs]
  have hX' : X'.Nonempty := by
    obtain ⟨s,hs⟩ := hSn
    have hpos : (0 : ℝ) < X.card := by exact_mod_cast card_pos.mpr hX
    have hpos' := (mul_pos hp0 hpos).trans_le (hd s hs)
    have hnat : 0 < (D' s).card := by exact_mod_cast hpos'
    obtain ⟨x,hx⟩ := card_pos.mp hnat
    exact ⟨x,hdsub s hs hx⟩
  have hc' : (X'.card : ℝ) ≤ X.card := by
    exact_mod_cast card_le_card (sdiff_subset : X' ⊆ X)
  obtain ⟨R,hR,hr,pick⟩ := finite_hitting_set_log X' S D' p hp0 hp1 hX' hSn hdsub
    (fun s hs => (mul_le_mul_of_nonneg_left hc' hp0.le).trans (hd s hs))
  refine ⟨R,hR,hr.trans hblock,?_⟩
  intro s hs
  obtain ⟨a,ha,had⟩ := pick s hs
  exact ⟨a,ha,(mem_sdiff.mp had).1⟩

/-- For each target, distinct neighbor rows yield distinct integer
differences. A common hitting set of those differences produces matches. -/
theorem finite_neighbor_differences_hit (targets rows pool : Family) (D : ℤ → Family)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (hpool : pool.Nonempty) (ht : targets.Nonempty)
    (hpoolSub : ∀ s ∈ targets, ∀ v ∈ rows ∩ D s, s-v ∈ pool)
    (hlower : ∀ s ∈ targets, p * pool.card ≤ ((rows ∩ D s).card : ℝ)) :
    ∃ diffs ⊆ pool, diffs.card ≤ ⌈(Real.log targets.card+1)/p⌉₊ ∧
      ∀ s ∈ targets, ∃ v ∈ rows ∩ D s, s-v ∈ diffs := by
  let C := fun s : ℤ => (rows ∩ D s).image (fun v => s-v)
  have hc : ∀ s, (C s).card = (rows ∩ D s).card := by
    intro s
    apply card_image_of_injOn
    intro x _ y _ h
    dsimp at h
    omega
  obtain ⟨diffs,hdif,hcard,hits⟩ :=
    finite_hitting_set_log pool targets C p hp0 hp1 hpool ht
      (by
        intro s hs d hd
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hd
        exact hpoolSub s hs v hv)
      (by
        intro s hs
        rw [hc]
        exact hlower s hs)
  refine ⟨diffs,hdif,hcard,?_⟩
  intro s hs
  obtain ⟨d,hd,hC⟩ := hits s hs
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hC
  exact ⟨v,hv,hd⟩

end PSCC

