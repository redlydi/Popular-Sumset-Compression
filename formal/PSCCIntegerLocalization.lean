import PSCCCyclicLocalization
import PSCCUnwrap

set_option maxHeartbeats 800000

namespace PSCC
open Finset
open scoped Pointwise

theorem image_filter_mem_eq {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (F : Finset β) (f : α → β) (sub : F ⊆ A.image f) :
    (A.filter (fun x => f x ∈ F)).image f = F := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (sub hx)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hy,hx⟩)

/-- The finite localization conclusions apply to the original integer
    windows: neither representations nor neighborhood sizes are changed
    by the cyclic short-interval model. -/
theorem finite_integer_localization (A S : Family) (m k₀ j : ℕ)
    (hA : A.Nonempty) (Ashort : ∀ x ∈ A, 0 ≤ x ∧ x ≤ (m:ℤ))
    (Sshort : ∀ s ∈ S, 0 ≤ s ∧ s ≤ 2*(m:ℤ))
    (hm : k₀ < 20*(m+1)) (hj : 0 < j) (δ M : ℝ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (popular : ∀ s ∈ S, δ*A.card ≤ ((partners A s).card:ℝ))
    (radii :
      let e := δ/100
      let κ := e^2/1000
      ∀ k : ℕ, 0 < k →
        (k:ℝ)*(κ/2)^2/4 ≤ (2/κ)*Real.log ((↑(20*(m+1):ℕ):ℝ)/(k₀+1))+(κ/2)^2/4 →
        let t := e/(1000*k)
        (k:ℝ)*Real.log (2/t) ≤ j*Real.log (1+e^2/2) ∧
        (k:ℝ)*Real.log (4/(t/j)) ≤ j*Real.log 2 ∧
        M ≤ (↑(20*(m+1):ℕ):ℝ)*((t/j/(2*j))/2)^k) :
    let n : ℝ := A.card
    let e := δ/100
    let τ := δ^2/64
    let κ := e^2/1000
    ∃ (C T E E₁ E₂ Q W : Family),
      C ⊆ A ∧ T = S \ (E₁ ∪ E₂) ∧ E₁ ⊆ S ∧ E₂ ⊆ S ∧ E.card ≤ 2*k₀ ∧
      (∀ s t : ℤ, s ∈ S → t ∈ S → (s-t ∈ E ↔ t-s ∈ E)) ∧
      (∀ U ⊆ E₁, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
        (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
      (∀ U ⊆ E₂, (∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) →
        (U.card:ℝ) ≤ (e^2/16-κ)⁻¹) ∧
      (∀ s ∈ T, δ*n/2 ≤ reps C A s) ∧
      ((C-Q).card:ℝ) ≤ 2*n/τ ∧ ((T-Q).card:ℝ) ≤ 2*n/δ ∧
      ((Q+W).card:ℝ) ≤ 2*Q.card ∧ M ≤ Q.card ∧ M ≤ W.card := by
  classical
  intro n e τ κ
  let N := 20*(m+1)
  haveI : NeZero N := ⟨by dsimp [N]; omega⟩
  let c (x : ℤ) : ZMod N := x
  let Ac := A.image c
  let Sc := S.image c
  have injA := (intCast_inj_on_short_interval N 0 m (by dsimp [N]; push_cast; omega))
  have injS := (intCast_inj_on_short_interval N 0 (2*(m:ℤ)) (by dsimp [N]; push_cast; omega))
  have cardA : Ac.card = A.card := card_image_of_injOn (injA.mono Ashort)
  have plc (s : ZMod N) (hs : s ∈ Sc) : δ*Ac.card ≤ ((Ac.filter fun x => s-x ∈ Ac).card:ℝ) := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hs
    rw [cardA,← short_partner_card_cast m A z Ashort (Sshort z hz)]
    exact popular z hz
  obtain ⟨Cc,Tc,Ec,D₁,D₂,Qc,Wc,cc,tc,ds₁,ds₂,ce,evenE,b₁,b₂,rc,nc,nt,dbl,hQ,hW,qphase,wphase⟩ :=
    finite_cyclic_localization Ac Sc (hA.image c) δ δ0 δ1 k₀ j hm hj M plc radii
  let C := A.filter (fun x => c x ∈ Cc)
  let E₁ := S.filter (fun s => c s ∈ D₁)
  let E₂ := S.filter (fun s => c s ∈ D₂)
  let T := S \ (E₁∪E₂)
  let E := Ec.image ZMod.valMinAbs
  let Q := Qc.image ZMod.valMinAbs
  let W := Wc.image ZMod.valMinAbs
  have Cimage : C.image c = Cc := image_filter_mem_eq A Cc c cc
  have Timage : T.image c = Tc := by
    rw [tc,← image_filter_mem_eq S (Sc \ (D₁∪D₂)) c (sdiff_subset)]
    congr 1
    ext x
    simp only [T,E₁,E₂,mem_sdiff,mem_union,mem_filter]
    constructor
    · rintro ⟨hx,hh⟩
      exact ⟨hx,mem_image_of_mem c hx,fun H => hh (H.elim
        (fun hd => Or.inl ⟨hx,hd⟩) (fun hd => Or.inr ⟨hx,hd⟩))⟩
    · rintro ⟨hx,_,hh⟩
      exact ⟨hx,fun H => hh (H.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2))⟩
  have te (x y : ℤ) (hx : x ∈ S) (hy : y ∈ S) : x-y ∈ E ↔ c x-c y ∈ Ec := by
    have H := centered_target_sub_no_wrap m x y (Sshort x hx) (Sshort y hy)
    constructor
    · intro h
      obtain ⟨d,hd,ed⟩ := mem_image.mp h
      have eq : d = c x-c y := by
        rw [← ZMod.coe_valMinAbs d,ed,← H,ZMod.coe_valMinAbs]
      rwa [← eq]
    · intro h
      exact mem_image.mpr ⟨c x-c y,h,H⟩
  have indep (D : Finset (ZMod N)) (U : Family)
      (b : ∀ H ⊆ D, (∀ s ∈ H, ∀ t ∈ H, s ≠ t → s-t ∉ Ec) → (H.card:ℝ) ≤ (e^2/16-κ)⁻¹)
      (hu : U ⊆ S.filter (fun s => c s ∈ D))
      (hi : ∀ s ∈ U, ∀ t ∈ U, s ≠ t → s-t ∉ E) :
      (U.card:ℝ) ≤ (e^2/16-κ)⁻¹ := by
    have us : U ⊆ S := hu.trans (filter_subset _ _)
    have H := b (U.image c) (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (hu hz)).2) (by
      intro a ha b hb hab
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      exact fun he => hi x hx y hy (fun hh => hab (congrArg c hh))
        ((te x y (us hx) (us hy)).mpr he))
    rwa [card_image_of_injOn (injS.mono (fun x hx => Sshort x (us hx)))] at H
  have qsize : Q.card = Qc.card := card_image_of_injective _ ZMod.injective_valMinAbs
  have wsize : W.card = Wc.card := card_image_of_injective _ ZMod.injective_valMinAbs
  have phase (x : ZMod N) : cyclicPhase 1 x = centeredFrequencyOne x := by
    change ZMod.toAddCircle (1*x) = _
    unfold centeredFrequencyOne
    rw [one_mul,← ZMod.toAddCircle_intCast (N:=N) x.valMinAbs,ZMod.coe_valMinAbs]
  have ppQ (x : ZMod N) (hx : x ∈ Qc) : ‖centeredFrequencyOne x‖ ≤ 1/20 := by
    rw [← phase]; exact qphase x hx
  have ppW (x : ZMod N) (hx : x ∈ Wc) : ‖centeredFrequencyOne x‖ ≤ 1/20 := by
    rw [← phase]; exact wphase x hx
  have Csub : C ⊆ A := filter_subset _ _
  have Cs (x : ℤ) (hx : x ∈ C) : 0 ≤ x ∧ x ≤ 2*(m:ℤ) := by
    have := Ashort x (Csub hx)
    omega
  have Ts (x : ℤ) (hx : x ∈ T) : 0 ≤ x ∧ x ≤ 2*(m:ℤ) :=
    Sshort x (mem_sdiff.mp hx).1
  have auxSub (U : Family) (hu : ∀ x ∈ U, 0 ≤ x ∧ x ≤ 2*(m:ℤ)) :
      (U-Q).card = (U.image c-Qc).card := by
    rw [show U-Q = diff U Q by ext x; simp only [mem_sub,diff,mem_biUnion,mem_image]]
    have eq : U.image c-Qc = (U.image c).biUnion (fun y => Qc.image (fun z => y-z)) := by
      ext x; simp only [mem_sub,mem_biUnion,mem_image]
    rw [eq]
    exact short_diff_card_cast m U Qc hu ppQ
  have auxAdd : (Q+W).card = (Qc+Wc).card := by
    rw [show Q+W = Q.biUnion (fun x => W.image (fun y => x+y)) by
      ext x; simp only [mem_add,mem_biUnion,mem_image]]
    rw [show Qc+Wc = Qc.biUnion (fun x => Wc.image (fun y => x+y)) by
      ext x; simp only [mem_add,mem_biUnion,mem_image]]
    exact centered_period_add_card m Qc Wc ppQ ppW
  refine ⟨C,T,E,E₁,E₂,Q,W,Csub,rfl,filter_subset _ _,filter_subset _ _,
    card_image_le.trans ce,?_,(fun U => indep D₁ U b₁),(fun U => indep D₂ U b₂),?_,?_,?_,?_,?_,?_⟩
  · intro s t hs ht
    rw [te s t hs ht,te t s ht hs]
    constructor <;> intro H <;> simpa only [neg_sub] using evenE _ H
  · intro s hs
    have H := rc (c s) (Timage ▸ mem_image_of_mem c hs)
    rw [cardA,← Cimage,← short_mixed_partner_card_cast m A C s Ashort
      (fun x hx => Ashort x (Csub hx)) (Ts s hs)] at H
    exact H
  · rw [auxSub C Cs,Cimage]; simpa only [cardA] using nc
  · rw [auxSub T Ts,Timage]; simpa only [cardA] using nt
  · rw [auxAdd,qsize]; exact dbl
  · rwa [qsize]
  · rwa [wsize]

end PSCC
