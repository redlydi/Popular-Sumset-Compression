import PSCC
namespace PSCC
open Finset

/-- A large weighted average forces positive weight on the large coefficients. -/
theorem spectral_removed_mass {ι : Type*} (P : Finset ι) (w b : ι → ℝ)
    (κ : ℝ) (hκ : 0 ≤ κ) (hw : ∀ i ∈ P, 0 ≤ w i)
    (wt : ∑ i ∈ P, w i ≤ 1) (bound : ∀ i ∈ P, b i ≤ 1)
    (large : κ < ∑ i ∈ P, w i * b i) :
    κ/2 < ∑ i ∈ P.filter (fun i => κ/2 ≤ |b i|), w i := by
  classical
  let H := P.filter (fun i => κ/2 ≤ |b i|)
  have hp (i : ι) (hi : i ∈ P) :
      w i * b i ≤ (if i ∈ H then w i else 0) + w i * (κ/2) := by
    by_cases h : i ∈ H
    · simpa only [if_pos h] using
        (mul_le_of_le_one_right (hw i hi) (bound i hi)).trans
          (le_add_of_nonneg_right (mul_nonneg (hw i hi) (by linarith)))
    · have hnot : ¬ κ/2 ≤ |b i| := fun e => h (mem_filter.mpr ⟨hi,e⟩)
      simp only [if_neg h, zero_add]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (lt_of_not_ge hnot).le) (hw i hi)
  have he := sum_le_sum hp
  rw [sum_add_distrib, ← sum_mul] at he
  have hh : (∑ i ∈ P, if i ∈ H then w i else 0) = ∑ i ∈ H, w i := by
    rw [← sum_filter]
    congr 1
    ext i
    exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [hh] at he
  have ht := mul_le_mul_of_nonneg_right wt (show 0 ≤ κ/2 by linarith)
  change κ/2 < ∑ i ∈ H, w i
  linarith only [large, he, ht]

/-- A set of same-sign exceptional correlations yields the mass loss, using
a uniform finite mean over the chosen differences. -/
theorem spectral_step {ι D : Type*} (P : Finset ι) (U : Finset D)
    (w : ι → ℝ) (χ : ι → D → ℝ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (wt : ∑ i ∈ P, w i ≤ 1)
    (hU : U.Nonempty) (bound : ∀ i ∈ P, ∀ d ∈ U, χ i d ≤ 1)
    (large : ∀ d ∈ U, κ < ∑ i ∈ P, w i * χ i d) :
    κ/2 < ∑ i ∈ P.filter (fun i => κ/2 ≤ |(∑ d ∈ U, χ i d) / (U.card : ℝ)|), w i := by
  have hcard : (0:ℝ) < U.card := by exact_mod_cast card_pos.mpr hU
  apply spectral_removed_mass P w _ κ hκ hw wt
  · intro i hi
    apply (div_le_iff₀ hcard).mpr
    calc
      _ ≤ ∑ d ∈ U, (1 : ℝ) := sum_le_sum (fun d hd => bound i hi d hd)
      _ = _ := by simp
  · simp_rw [← mul_div_assoc, mul_sum, div_eq_mul_inv]
    rw [← sum_mul, sum_comm, ← div_eq_mul_inv]
    apply (lt_div_iff₀ hcard).mpr
    simpa [mul_comm] using sum_lt_sum_of_nonempty hU large

end PSCC


namespace PSCC
open Finset

/-- Finite removal recursion. Every removed chunk has a certificate obtained
at some intermediate residual, all remaining indices satisfy Good, and the
number of removals is bounded by the initial total mass divided by c. -/
theorem spectral_peel {ι : Type*} (P : Finset ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0 < c) (Good : Finset ι → Prop)
    (Cert : Finset ι → Finset ι → Prop)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (step : ∀ Q ⊆ P, ¬ Good Q →
      ∃ H ⊆ Q, Cert Q H ∧ c < ∑ i ∈ H, w i) :
    ∃ Q ⊆ P, ∃ chunks : List (Finset ι),
      Good Q ∧
      (∀ H ∈ chunks, ∃ V ⊆ P, H ⊆ V ∧ Cert V H) ∧
      (∀ i ∈ P, i ∈ Q ∨ ∃ H ∈ chunks, i ∈ H) ∧
      (chunks.length : ℝ)*c + (∑ i ∈ Q, w i) ≤ ∑ i ∈ P, w i := by
  classical
  revert hw step
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro hw step
    by_cases h : Good P
    · exact ⟨P, Subset.rfl, [], h, by simp, fun i hi => Or.inl hi, by simp⟩
    · obtain ⟨H, hHP, cert, mass⟩ := step P Subset.rfl h
      have hH : H.Nonempty := by
        by_contra ht
        rw [not_nonempty_iff_eq_empty.mp ht, sum_empty] at mass
        linarith
      have subQ : P \ H ⊆ P := sdiff_subset
      have strict : P \ H ⊂ P := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨subQ, ?_⟩
        intro e
        obtain ⟨i, hi⟩ := hH
        exact (mem_sdiff.mp (show i ∈ P \ H from e.symm ▸ hHP hi)).2 hi
      obtain ⟨Q, hQ, chunks, good, record, cover, budget⟩ :=
        ih _ strict (fun i hi => hw i (subQ hi)) (fun V hV => step V (hV.trans subQ))
      refine ⟨Q, hQ.trans subQ, H :: chunks, good, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with he | hb
        · subst B
          exact ⟨P, Subset.rfl, hHP, cert⟩
        · obtain ⟨V, hV, hBV, hcert⟩ := record B hb
          exact ⟨V, hV.trans subQ, hBV, hcert⟩
      · intro i hi
        by_cases hit : i ∈ H
        · exact Or.inr ⟨H, List.mem_cons_self .., hit⟩
        · rcases cover i (mem_sdiff.mpr ⟨hi,hit⟩) with yes | ⟨B,hB,hiB⟩
          · exact Or.inl yes
          · exact Or.inr ⟨B, List.mem_cons_of_mem _ hB, hiB⟩
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have he := sum_sdiff hHP (f := w)
        linarith only [budget, he, mass]

end PSCC


namespace PSCC
open Finset

/-- The actual bounded-real-character spectral step. A large exceptional set
contains a same-sign subfamily with more than m members, and the large
absolute Fourier averages on that subfamily have positive weight. -/
theorem spectral_exception_step {ι D : Type*} (P : Finset ι) (D0 : Finset D)
    (w : ι → ℝ) (χ : ι → D → ℝ) (κ : ℝ) (hκ : 0 ≤ κ) (m : ℕ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (wt : ∑ i ∈ P, w i ≤ 1)
    (bound : ∀ i ∈ P, ∀ d ∈ D0, |χ i d| ≤ 1)
    (hlarge : 2*m < (D0.filter (fun d => κ < |∑ i ∈ P, w i * χ i d|)).card) :
    ∃ U ⊆ D0, m < U.card ∧
      κ/2 < ∑ i ∈ P.filter (fun i => κ/2 ≤ |(∑ d ∈ U, χ i d) / (U.card : ℝ)|), w i := by
  classical
  let a (d : D) : ℝ := ∑ i ∈ P, w i * χ i d
  let Upos := D0.filter (fun d => κ < a d)
  let Uneg := D0.filter (fun d => κ < -a d)
  have he : D0.filter (fun d => κ < |a d|) = Upos ∪ Uneg := by
    ext d
    simp only [Upos, Uneg, mem_filter, mem_union, lt_abs]
    tauto
  change 2*m < (D0.filter (fun d => κ < |a d|)).card at hlarge
  rw [he] at hlarge
  have hc := card_union_le Upos Uneg
  have alt : m < Upos.card ∨ m < Uneg.card := by omega
  obtain h | h := alt
  · have hs : Upos ⊆ D0 := filter_subset _ _
    refine ⟨Upos, hs, h, spectral_step P Upos w χ κ hκ hw wt
      (card_pos.mp (by omega)) ?_ ?_⟩
    · exact fun i hi d hd => (le_abs_self _).trans (bound i hi d (hs hd))
    · exact fun d hd => (mem_filter.mp hd).2
  · have hs : Uneg ⊆ D0 := filter_subset _ _
    refine ⟨Uneg, hs, h, ?_⟩
    have H := spectral_step P Uneg w (fun i d => -χ i d) κ hκ hw wt
      (card_pos.mp (by omega))
      (fun i hi d hd => (neg_le_abs _).trans (bound i hi d (hs hd))) (by
        intro d hd
        simp_rw [mul_neg, sum_neg_distrib]
        exact (mem_filter.mp hd).2)
    simpa only [sum_neg_distrib, neg_div, abs_neg] using H

end PSCC

namespace PSCC
open Finset

/-- Decompose the original finite weighted spectrum, with a large witness
    set for every extracted chunk. The residual is small except at at most
    2m differences. -/
theorem spectral_decomposition_small_exceptions {ι D : Type*}
    (P : Finset ι) (D0 : Finset D) (w : ι → ℝ) (χ : ι → D → ℝ)
    (κ : ℝ) (hκ : 0 < κ) (m : ℕ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (wt : ∑ i ∈ P, w i ≤ 1)
    (bound : ∀ i ∈ P, ∀ d ∈ D0, |χ i d| ≤ 1) :
    ∃ Q ⊆ P, ∃ E ⊆ D0, ∃ chunks : List (Finset ι),
      E.card ≤ 2*m ∧
      (∀ d ∈ D0, d ∉ E → |∑ i ∈ Q, w i*χ i d| ≤ κ) ∧
      (∀ H ∈ chunks, ∃ U ⊆ D0, m < U.card ∧
        ∀ i ∈ H, κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|) ∧
      (∀ i ∈ P, i ∈ Q ∨ ∃ H ∈ chunks, i ∈ H) ∧
      (chunks.length : ℝ) ≤ 2/κ := by
  classical
  let exceptions (Q : Finset ι) := D0.filter (fun d => κ < |∑ i ∈ Q, w i*χ i d|)
  let Good (Q : Finset ι) := (exceptions Q).card ≤ 2*m
  let Cert (_Q H : Finset ι) := ∃ U ⊆ D0, m < U.card ∧
    ∀ i ∈ H, κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|
  have step : ∀ Q ⊆ P, ¬ Good Q → ∃ H ⊆ Q, Cert Q H ∧ κ/2 < ∑ i ∈ H, w i := by
    intro Q hQ hn
    have massQ : ∑ i ∈ Q, w i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hQ (fun i hi _ => hw i hi)).trans wt
    obtain ⟨U,hU,big,hmass⟩ := spectral_exception_step Q D0 w χ κ hκ.le m
      (fun i hi => hw i (hQ hi)) massQ (fun i hi => bound i (hQ hi)) (lt_of_not_ge hn)
    let H := Q.filter (fun i => κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|)
    exact ⟨H,filter_subset _ _,⟨U,hU,big,fun i hi => (mem_filter.mp hi).2⟩,hmass⟩
  obtain ⟨Q,hQ,chunks,good,records,cover,budget⟩ :=
    spectral_peel P w (κ/2) (by positivity) Good Cert hw step
  refine ⟨Q,hQ,exceptions Q,filter_subset _ _,chunks,good,?_,?_,cover,?_⟩
  · intro d hd hne
    exact le_of_not_gt (fun hl => hne (mem_filter.mpr ⟨hd,hl⟩))
  · intro H hH
    obtain ⟨V,_,_,cert⟩ := records H hH
    exact cert
  · have pos : 0 ≤ ∑ i ∈ Q, w i := sum_nonneg fun i hi => hw i (hQ hi)
    apply (le_div_iff₀ hκ).mpr
    linarith only [budget,wt,pos]

end PSCC
namespace PSCC
open Finset

/-- Symmetry of the frequency chunk defined by a mean of real characters;
    needed to keep the residual Fourier projection real. -/
theorem spectral_filter_closed_under {ι D : Type*} (P : Finset ι) (U : Finset D)
    (inv : ι → ι) (χ : ι → D → ℝ) (t : ℝ)
    (closed : ∀ i ∈ P, inv i ∈ P) (even : ∀ i d, χ (inv i) d = χ i d) :
    ∀ i ∈ P.filter (fun a => t ≤ |(∑ d ∈ U, χ a d)/(U.card:ℝ)|),
      inv i ∈ P.filter (fun a => t ≤ |(∑ d ∈ U, χ a d)/(U.card:ℝ)|) := by
  intro i hi
  obtain ⟨hp, ht⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨closed i hp,by simpa only [even] using ht⟩

/-- Removing a symmetric chunk from a symmetric residual preserves the
    involutive symmetry. -/
theorem spectral_difference_closed_under {ι : Type*} [DecidableEq ι] (P H : Finset ι)
    (inv : ι → ι) (invol : Function.Involutive inv)
    (pclosed : ∀ i ∈ P, inv i ∈ P) (hclosed : ∀ i ∈ H, inv i ∈ H) :
    ∀ i ∈ P\H, inv i ∈ P\H := by
  intro i hi
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
  refine mem_sdiff.mpr ⟨pclosed i hp,?_⟩
  intro h
  exact hn (invol i ▸ hclosed (inv i) h)

end PSCC

namespace PSCC
open Finset

theorem spectral_peel_invariant {ι : Type*} [DecidableEq ι] (P : Finset ι) (w : ι → ℝ)
    (c : ℝ) (hc : 0 < c) (Good : Finset ι → Prop)
    (Cert : Finset ι → Finset ι → Prop) (Inv : Finset ι → Prop) (start : Inv P)
    (hw : ∀ i ∈ P, 0 ≤ w i)
    (step : ∀ Q ⊆ P, Inv Q → ¬ Good Q →
      ∃ H ⊆ Q, Inv (Q \ H) ∧ Cert Q H ∧ c < ∑ i ∈ H, w i) :
    ∃ Q ⊆ P, ∃ chunks : List (Finset ι),
      Good Q ∧ Inv Q ∧
      (∀ H ∈ chunks, ∃ V ⊆ P, H ⊆ V ∧ Cert V H) ∧
      (∀ i ∈ P, i ∈ Q ∨ ∃ H ∈ chunks, i ∈ H) ∧
      (chunks.length : ℝ)*c + (∑ i ∈ Q, w i) ≤ ∑ i ∈ P, w i := by
  classical
  revert start hw step
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    intro start hw step
    by_cases h : Good P
    · exact ⟨P, Subset.rfl, [], h, start, by simp, fun i hi => Or.inl hi, by simp⟩
    · obtain ⟨H, hHP, invQ, cert, mass⟩ := step P Subset.rfl start h
      have hH : H.Nonempty := by
        by_contra ht
        rw [not_nonempty_iff_eq_empty.mp ht, sum_empty] at mass
        linarith
      have subQ : P \ H ⊆ P := sdiff_subset
      have strict : P \ H ⊂ P := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨subQ, ?_⟩
        intro e
        obtain ⟨i, hi⟩ := hH
        exact (mem_sdiff.mp (show i ∈ P \ H from e.symm ▸ hHP hi)).2 hi
      obtain ⟨Q, hQ, chunks, good, stable, record, cover, budget⟩ :=
        ih _ strict invQ (fun i hi => hw i (subQ hi)) (fun V hV => step V (hV.trans subQ))
      refine ⟨Q, hQ.trans subQ, H :: chunks, good, stable, ?_, ?_, ?_⟩
      · intro B hB
        rcases List.mem_cons.mp hB with he | hb
        · subst B
          exact ⟨P, Subset.rfl, hHP, cert⟩
        · obtain ⟨V, hV, hBV, hcert⟩ := record B hb
          exact ⟨V, hV.trans subQ, hBV, hcert⟩
      · intro i hi
        by_cases hit : i ∈ H
        · exact Or.inr ⟨H, List.mem_cons_self .., hit⟩
        · rcases cover i (mem_sdiff.mpr ⟨hi,hit⟩) with yes | ⟨B,hB,hiB⟩
          · exact Or.inl yes
          · exact Or.inr ⟨B, List.mem_cons_of_mem _ hB, hiB⟩
      · rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        have he := sum_sdiff hHP (f := w)
        linarith only [budget, he, mass]

end PSCC

namespace PSCC
open Finset

theorem spectral_decomposition_symmetric {ι D : Type*} [DecidableEq ι]
    (P : Finset ι) (D0 : Finset D) (w : ι → ℝ) (χ : ι → D → ℝ)
    (κ : ℝ) (hκ : 0 < κ) (m : ℕ)
    (hw : ∀ i ∈ P, 0 ≤ w i) (wt : ∑ i ∈ P, w i ≤ 1)
    (inv : ι → ι) (invol : Function.Involutive inv)
    (start : ∀ i ∈ P, inv i ∈ P) (even : ∀ i d, χ (inv i) d = χ i d)
    (bound : ∀ i ∈ P, ∀ d ∈ D0, |χ i d| ≤ 1) :
    ∃ Q ⊆ P, ∃ E ⊆ D0, ∃ chunks : List (Finset ι),
      E.card ≤ 2*m ∧ (∀ i ∈ Q, inv i ∈ Q) ∧
      (∀ d ∈ D0, d ∉ E → |∑ i ∈ Q, w i*χ i d| ≤ κ) ∧
      (∀ H ∈ chunks, ∃ U ⊆ D0, m < U.card ∧
        ∀ i ∈ H, κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|) ∧
      (∀ i ∈ P, i ∈ Q ∨ ∃ H ∈ chunks, i ∈ H) ∧
      (chunks.length : ℝ) ≤ 2/κ := by
  classical
  let exceptions (Q : Finset ι) := D0.filter (fun d => κ < |∑ i ∈ Q, w i*χ i d|)
  let Good (Q : Finset ι) := (exceptions Q).card ≤ 2*m
  let Cert (_Q H : Finset ι) := ∃ U ⊆ D0, m < U.card ∧
    ∀ i ∈ H, κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|
  let Inv (Q : Finset ι) := ∀ i ∈ Q, inv i ∈ Q
  have step : ∀ Q ⊆ P, Inv Q → ¬ Good Q →
      ∃ H ⊆ Q, Inv (Q \ H) ∧ Cert Q H ∧ κ/2 < ∑ i ∈ H, w i := by
    intro Q hQ stable hn
    have massQ : ∑ i ∈ Q, w i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg hQ (fun i hi _ => hw i hi)).trans wt
    obtain ⟨U,hU,big,hmass⟩ := spectral_exception_step Q D0 w χ κ hκ.le m
      (fun i hi => hw i (hQ hi)) massQ (fun i hi => bound i (hQ hi)) (lt_of_not_ge hn)
    let H := Q.filter (fun i => κ/2 ≤ |(∑ d ∈ U, χ i d)/(U.card:ℝ)|)
    exact ⟨H,filter_subset _ _,
      spectral_difference_closed_under Q H inv invol stable
        (spectral_filter_closed_under Q U inv χ (κ/2) stable even),
      ⟨U,hU,big,fun i hi => (mem_filter.mp hi).2⟩,hmass⟩
  obtain ⟨Q,hQ,chunks,good,stable,records,cover,budget⟩ :=
    spectral_peel_invariant P w (κ/2) (by positivity) Good Cert Inv start hw step
  refine ⟨Q,hQ,exceptions Q,filter_subset _ _,chunks,good,stable,?_,?_,cover,?_⟩
  · intro d hd hne
    exact le_of_not_gt (fun hl => hne (mem_filter.mpr ⟨hd,hl⟩))
  · intro H hH
    obtain ⟨V,_,_,cert⟩ := records H hH
    exact cert
  · have pos : 0 ≤ ∑ i ∈ Q, w i := sum_nonneg fun i hi => hw i (hQ hi)
    apply (le_div_iff₀ hκ).mpr
    linarith only [budget,wt,pos]

end PSCC
