import PSCC
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.Normed.Group.AddCircle

namespace PSCC
open Finset

/-- Integer representatives in an interval of diameter less than N are
injectively embedded in ZMod N. -/
theorem intCast_inj_on_short_interval (N : ℕ) (lo hi : ℤ)
    (hlen : hi-lo < N) : Set.InjOn (fun x : ℤ => (x : ZMod N)) (Set.Icc lo hi) := by
  intro x hx y hy he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y N).mp he
  have hb : |y-x| < (N : ℤ) := by
    rw [abs_lt]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hb)).symm

/-- The frequency-one phase on the unit circle, written using the centered
representative of a residue. -/
noncomputable def centeredFrequencyOne {N : ℕ} (x : ZMod N) : UnitAddCircle :=
  (((x.valMinAbs : ℤ) : ℝ) / N : ℝ)

theorem centeredFrequencyOne_norm {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖centeredFrequencyOne x‖ = |((x.valMinAbs : ℤ) : ℝ)| / (N : ℝ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
  have h0 := x.valMinAbs_mem_Ioc
  have h1 : -(N : ℝ) < (x.valMinAbs : ℝ)*2 := by exact_mod_cast h0.1
  have h2 : (x.valMinAbs : ℝ)*2 ≤ (N : ℝ) := by exact_mod_cast h0.2
  have hq : |(x.valMinAbs : ℝ)| ≤ (N : ℝ)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hz : |(x.valMinAbs : ℝ)/(N : ℝ)| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_div, abs_of_pos hN, abs_one, div_le_iff₀ hN]
    linarith
  unfold centeredFrequencyOne
  rw [(AddCircle.norm_coe_eq_abs_iff (p := (1:ℝ)) one_ne_zero).mpr hz, abs_div, abs_of_pos hN]

theorem centeredFrequencyOne_small (m : ℕ) (x : ZMod (20*(m+1)))
    (hx : ‖centeredFrequencyOne x‖ ≤ 1/20) :
    |x.valMinAbs| ≤ (m : ℤ)+1 := by
  haveI : NeZero (20*(m+1)) := ⟨by omega⟩
  have hn : (0 : ℝ) < ((20*(m+1) : ℕ) : ℝ) := by positivity
  rw [centeredFrequencyOne_norm, div_le_iff₀ hn] at hx
  have hh : |(x.valMinAbs : ℝ)| ≤ (m : ℝ)+1 := by
    push_cast at hx
    linarith
  exact_mod_cast hh

/-- Integer differences against a small centered cyclic period set preserve
their cardinalities after reduction modulo 20(m+1). -/
theorem short_diff_card_cast (m : ℕ) (S : Finset ℤ) (Q : Finset (ZMod (20*(m+1))))
    (hS : ∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m : ℤ))
    (hQ : ∀ q ∈ Q, ‖centeredFrequencyOne q‖ ≤ 1/20) :
    (diff S (Q.image ZMod.valMinAbs)).card =
      ((S.image (fun s : ℤ => (s : ZMod (20*(m+1))))).biUnion
        (fun s => Q.image (fun q => s-q))).card := by
  classical
  let c (s : ℤ) : ZMod (20*(m+1)) := s
  let D := diff S (Q.image ZMod.valMinAbs)
  have he : D.image c = (S.image c).biUnion (fun s => Q.image (fun q => s-q)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
      refine mem_biUnion.mpr ⟨c s,mem_image.mpr ⟨s,hs,rfl⟩,mem_image.mpr ⟨q,hq,?_⟩⟩
      simp [c, Int.cast_sub, ZMod.coe_valMinAbs]
    · intro hz
      obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hz
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hh
      refine mem_image.mpr ⟨u-q.valMinAbs,mem_biUnion.mpr ⟨u,hu,mem_image.mpr
        ⟨q.valMinAbs,mem_image.mpr ⟨q,hq,rfl⟩,rfl⟩⟩,?_⟩
      simp [c,Int.cast_sub,ZMod.coe_valMinAbs]
  have hsub : (D : Set ℤ) ⊆ Set.Icc (-(m:ℤ)-1) (3*(m:ℤ)+1) := by
    intro x hx
    obtain ⟨s,hs,hh⟩ := mem_biUnion.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hh
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    have ha := abs_le.mp (centeredFrequencyOne_small m q (hQ q hq))
    exact ⟨by linarith [(hS s hs).1,ha.2],by linarith [(hS s hs).2,ha.1]⟩
  rw [← he]
  exact (card_image_of_injOn ((intCast_inj_on_short_interval _ _ _ (by push_cast; omega)).mono hsub)).symm

end PSCC


namespace PSCC

/-- Two small periods add without wrapping in the centered representatives. -/
theorem centered_period_add_no_wrap (m : ℕ) (u v : ZMod (20*(m+1)))
    (hu : ‖centeredFrequencyOne u‖ ≤ 1/20) (hv : ‖centeredFrequencyOne v‖ ≤ 1/20) :
    (u+v).valMinAbs = u.valMinAbs+v.valMinAbs := by
  haveI : NeZero (20*(m+1)) := ⟨by omega⟩
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by simp, ?_⟩
  have hU := abs_le.mp (centeredFrequencyOne_small m u hu)
  have hV := abs_le.mp (centeredFrequencyOne_small m v hv)
  push_cast
  constructor <;> linarith [hU.1,hU.2,hV.1,hV.2]

/-- Difference of two targets in [0,2m] is its genuine centered residue.
This justifies lifting the exceptional graph's differences to integers. -/
theorem centered_target_sub_no_wrap (m : ℕ) (s t : ℤ)
    (hs : 0 ≤ s ∧ s ≤ 2*(m:ℤ)) (ht : 0 ≤ t ∧ t ≤ 2*(m:ℤ)) :
    ((s : ZMod (20*(m+1))) - (t : ZMod (20*(m+1)))).valMinAbs = s-t := by
  haveI : NeZero (20*(m+1)) := ⟨by omega⟩
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by push_cast; rfl, ?_⟩
  push_cast
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2]

end PSCC


namespace PSCC
open Finset

/-- Centered integer period sums are precisely the centered image of
cyclic period sums, and have the same cardinality. -/
theorem centered_period_add_card (m : ℕ) (Q W : Finset (ZMod (20*(m+1))))
    (hQ : ∀ q ∈ Q, ‖centeredFrequencyOne q‖ ≤ 1/20)
    (hW : ∀ w ∈ W, ‖centeredFrequencyOne w‖ ≤ 1/20) :
    ((Q.image ZMod.valMinAbs).biUnion
       (fun q => (W.image ZMod.valMinAbs).image (fun w => q+w))).card =
      (Q.biUnion (fun q => W.image (fun w => q+w))).card := by
  classical
  let T := Q.biUnion (fun q => W.image (fun w => q+w))
  have he : T.image ZMod.valMinAbs = (Q.image ZMod.valMinAbs).biUnion
        (fun q => (W.image ZMod.valMinAbs).image (fun w => q+w)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨q,hq,hwim⟩ := mem_biUnion.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hwim
      rw [centered_period_add_no_wrap m q w (hQ q hq) (hW w hw)]
      exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hq,mem_image_of_mem _ (mem_image_of_mem _ hw)⟩
    · intro hz
      obtain ⟨x,hx,hyim⟩ := mem_biUnion.mp hz
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hyim
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨q+w,mem_biUnion.mpr ⟨q,hq,mem_image_of_mem _ hw⟩,
        centered_period_add_no_wrap m q w (hQ q hq) (hW w hw)⟩
  rw [← he]
  exact card_image_of_injective _ ZMod.injective_valMinAbs

/-- Modular representations of s in the embedded short interval are exactly
integer representations, with both summands in A. -/
theorem short_partner_card_cast (m : ℕ) (A : Finset ℤ) (s : ℤ)
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ (m:ℤ))
    (hs : 0 ≤ s ∧ s ≤ 2*(m:ℤ)) :
    (partners A s).card =
      (Finset.filter (fun x : ZMod (20*(m+1)) =>
        (s : ZMod (20*(m+1))) - x ∈ A.image (fun y : ℤ => (y : ZMod (20*(m+1)))))
        (A.image (fun x : ℤ => (x : ZMod (20*(m+1)))))).card := by
  classical
  let c (x : ℤ) : ZMod (20*(m+1)) := x
  have he : (partners A s).image c =
      (A.image c).filter (fun x => c s - x ∈ A.image c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hxA,hy⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_image_of_mem _ hxA,?_⟩
      exact mem_image.mpr ⟨s-x,hy,by simp [c,Int.cast_sub]⟩
    · intro hz
      obtain ⟨hxim,hy⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hxim
      obtain ⟨y,hy,eq⟩ := mem_image.mp hy
      have hyx : y = s-x := by
        apply intCast_inj_on_short_interval (20*(m+1)) (-(m:ℤ)) (2*(m:ℤ))
          (by push_cast; omega)
        · exact ⟨by linarith [(hA y hy).1], by linarith [(hA y hy).2]⟩
        · exact ⟨by linarith [hs.1,(hA x hx).2], by linarith [hs.2,(hA x hx).1]⟩
        · simpa [c,Int.cast_sub] using eq
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hyx ▸ hy⟩)
  change _ = ((A.image c).filter (fun x => c s-x ∈ A.image c)).card
  rw [← he]
  symm
  apply card_image_of_injOn
  apply (intCast_inj_on_short_interval (20*(m+1)) 0 (m:ℤ) (by push_cast; omega)).mono
  intro x hx
  exact hA x (mem_filter.mp hx).1

end PSCC


namespace PSCC
open Finset

theorem short_mixed_partner_card_cast (m : ℕ) (A C : Finset ℤ) (s : ℤ)
    (hA : ∀ x ∈ A, 0 ≤ x ∧ x ≤ (m:ℤ))
    (hC : ∀ x ∈ C, 0 ≤ x ∧ x ≤ (m:ℤ))
    (hs : 0 ≤ s ∧ s ≤ 2*(m:ℤ)) :
    (C.filter (fun x => s-x ∈ A)).card =
      (Finset.filter (fun x : ZMod (20*(m+1)) =>
        (s : ZMod (20*(m+1))) - x ∈ A.image (fun y : ℤ => (y : ZMod (20*(m+1)))))
        (C.image (fun x : ℤ => (x : ZMod (20*(m+1)))))).card := by
  classical
  let c (x : ℤ) : ZMod (20*(m+1)) := x
  have he : (C.filter (fun x => s-x ∈ A)).image c =
      (C.image c).filter (fun x => c s - x ∈ A.image c) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      obtain ⟨hxA,hy⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_image_of_mem _ hxA,?_⟩
      exact mem_image.mpr ⟨s-x,hy,by simp [c,Int.cast_sub]⟩
    · intro hz
      obtain ⟨hxim,hy⟩ := mem_filter.mp hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hxim
      obtain ⟨y,hy,eq⟩ := mem_image.mp hy
      have hyx : y = s-x := by
        apply intCast_inj_on_short_interval (20*(m+1)) (-(m:ℤ)) (2*(m:ℤ))
          (by push_cast; omega)
        · exact ⟨by linarith [(hA y hy).1], by linarith [(hA y hy).2]⟩
        · exact ⟨by linarith [hs.1,(hC x hx).2], by linarith [hs.2,(hC x hx).1]⟩
        · simpa [c,Int.cast_sub] using eq
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hyx ▸ hy⟩)
  change _ = ((C.image c).filter (fun x => c s-x ∈ A.image c)).card
  rw [← he]
  symm
  apply card_image_of_injOn
  apply (intCast_inj_on_short_interval (20*(m+1)) 0 (m:ℤ) (by push_cast; omega)).mono
  intro x hx
  exact hC x (mem_filter.mp hx).1


end PSCC
