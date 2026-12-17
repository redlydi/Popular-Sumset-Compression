import PSCCPivots
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
namespace PSCC
open Finset
open scoped BigOperators Pointwise

/-- Dense fibers x∈X and s−x∈A yield cover by few translates of X−X.
Packing only intersections (s−X)∩A still suffices for the cover. -/
theorem piece_targets_translate_cover (A X S : Family) (β : ℝ) (hb : 0 < β)
    (dense : ∀ s ∈ S, β ≤ (A.filter (fun a => s-a ∈ X)).card) :
    ∃ P ⊆ S, (P.card : ℝ)*β ≤ A.card ∧ S ⊆ P+(X-X) := by
  let active := fun s : ℤ => A.filter (fun a => s-a ∈ X)
  obtain ⟨P,hP,_,hsize,hhit⟩ :=
    weighted_pivot_packing S A active (fun _ => 1) β hb
      (fun _ _ => zero_le_one) (fun _ _ => filter_subset _ _)
      (by intro s hs; simpa using dense s hs)
  refine ⟨P,hP,by simpa using hsize,?_⟩
  intro s hs
  obtain ⟨t,ht,hd⟩ := hhit s hs
  obtain ⟨a,hsA,htA⟩ := Finset.not_disjoint_iff.mp hd
  refine mem_add.mpr ⟨t,ht,s-t,?_,by omega⟩
  exact mem_sub.mpr ⟨s-a,(mem_filter.mp hsA).2,t-a,(mem_filter.mp htA).2,by omega⟩

theorem piece_signed_growth (X : Family) (hX : X.Nonempty) (K : ℚ≥0)
    (hK : ((X-X).card : ℚ≥0) ≤ K * X.card) (m n : ℕ) :
    (((m • X - n • X).card : ℚ≥0)) ≤ K ^ (m+n) * X.card := by
  have hn : (0 : ℚ≥0) < X.card := by exact_mod_cast card_pos.mpr hX
  have hd : ((X-X).card : ℚ≥0)/X.card ≤ K := (div_le_iff₀ hn).mpr hK
  exact (pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hX X m n).trans
    (mul_le_mul_right' (pow_le_pow_left' hd _) _)

theorem piece_difference_neighborhood_subset (X S P H : Family)
    (cover : S ⊆ P+(X-X)) (href : H ⊆ S-S) :
    X-H ⊆ (P-P)+((3:ℕ) • X - (2:ℕ) • X) := by
  intro u hu
  obtain ⟨x,hx,h,hh,rfl⟩ := mem_sub.mp hu
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp (href hh)
  obtain ⟨p,hp,D,hD,rfl⟩ := mem_add.mp (cover hs)
  obtain ⟨q,hq,E,hE,rfl⟩ := mem_add.mp (cover ht)
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hD
  obtain ⟨c,hc,e,he,rfl⟩ := mem_sub.mp hE
  have h₃ : x+b+c ∈ (3:ℕ) • X := by
    rw [show (3:ℕ)=2+1 by decide,add_nsmul,one_nsmul,two_nsmul]
    exact mem_add.mpr ⟨x+b,mem_add.mpr ⟨x,hx,b,hb,rfl⟩,c,hc,rfl⟩
  have h₂ : a+e ∈ (2:ℕ) • X := by
    rw [two_nsmul]
    exact mem_add.mpr ⟨a,ha,e,he,rfl⟩
  exact mem_add.mpr ⟨q-p,mem_sub.mpr ⟨q,hq,p,hp,rfl⟩,x+b+c-(a+e),
    mem_sub.mpr ⟨_,h₃,_,h₂,rfl⟩,by omega⟩

theorem piece_card_add_le (A B : Family) : (A+B).card ≤ A.card * B.card := by
  have h : (A ×ˢ B).image (fun p : ℤ × ℤ => p.1+p.2) = A+B := by
    ext x
    constructor
    · rintro hx
      obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp hp
      exact mem_add.mpr ⟨a,ha,b,hb,rfl⟩
    · rintro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
  rw [← h, ← card_product]
  exact card_image_le

theorem piece_difference_neighborhood_bound (X S P H : Family) (hX : X.Nonempty)
    (K : ℚ≥0) (hK : ((X-X).card : ℚ≥0) ≤ K * X.card)
    (cover : S ⊆ P+(X-X)) (href : H ⊆ S-S) :
    ((X-H).card : ℚ≥0) ≤ ((P.card : ℚ≥0)^2) * (K^5 * X.card) := by
  have hp : (P-P).card ≤ P.card*P.card := by
    rw [sub_eq_add_neg]
    simpa only [card_neg] using piece_card_add_le P (-P)
  have hc : ((X-H).card : ℚ≥0) ≤
      (((P-P).card : ℚ≥0) * (((3:ℕ) • X - (2:ℕ) • X).card : ℚ≥0)) := by
    exact_mod_cast (card_le_card (piece_difference_neighborhood_subset X S P H cover href)).trans
      (piece_card_add_le _ _)
  exact hc.trans (mul_le_mul' (by rw [pow_two]; exact_mod_cast hp)
    (piece_signed_growth X hX K hK 3 2))

theorem piece_cross_difference_bound (X Y S T P Q H : Family)
    (hX : X.Nonempty) (hY : Y.Nonempty) (K J : ℚ≥0)
    (hK : ((X-X).card : ℚ≥0) ≤ K * X.card)
    (hJ : ((Y-Y).card : ℚ≥0) ≤ J * Y.card)
    (coverX : S ⊆ P+(X-X)) (coverY : T ⊆ Q+(Y-Y))
    (hS : H ⊆ S-S) (hT : H ⊆ T-T) :
    (((X-Y).card : ℚ≥0) * H.card) ≤
      ((P.card : ℚ≥0)^2 * (K^5 * X.card)) *
      ((Q.card : ℚ≥0)^2 * (J^5 * Y.card)) := by
  calc
    _ ≤ ((X-H).card : ℚ≥0) * (Y-H).card := by
      exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub X H Y
    _ ≤ _ := mul_le_mul'
      (piece_difference_neighborhood_bound X S P H hX K hK coverX hS)
      (piece_difference_neighborhood_bound Y T Q H hY J hJ coverY hT)

theorem piece_cross_difference_to_pivot (X I Y : Family) (C D : ℚ≥0)
    (hC : ((X-I).card : ℚ≥0) ≤ C) (hD : ((I-Y).card : ℚ≥0) ≤ D) :
    ((X-Y).card : ℚ≥0) * I.card ≤ C*D := by
  have he : (Y-I).card = (I-Y).card := by
    rw [← card_neg (Y-I),neg_sub]
  calc
    _ ≤ ((X-I).card : ℚ≥0) * (Y-I).card := by
      exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub X I Y
    _ ≤ _ := mul_le_mul' hC (by rw [he]; exact hD)

theorem piece_ruzsa_translate_cover (X Z : Family) (hZ : Z.Nonempty) :
    ∃ P ⊆ X, (P.card : ℝ)*(Z.card : ℝ) ≤ ((X-Z).card : ℝ) ∧ X ⊆ P+(Z-Z) := by
  apply piece_targets_translate_cover (X-Z) Z X Z.card
  · exact_mod_cast card_pos.mpr hZ
  · intro x hx
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun z : ℤ => x-z)
    · intro z hz
      exact mem_filter.mpr ⟨mem_sub.mpr ⟨x,hx,z,hz,rfl⟩,by simpa only [sub_sub_cancel] using hz⟩
    · intro z _ w _ h
      dsimp at h
      omega

theorem piece_fourfold_model_bound (A P Z : Family) (hZ : Z.Nonempty) (K : ℚ≥0)
    (hK : ((Z-Z).card : ℚ≥0) ≤ K * Z.card) (hsub : A ⊆ P+(Z-Z)) :
    ((((2:ℕ) • A - (2:ℕ) • A).card : ℚ≥0)) ≤
      ((P.card : ℚ≥0)^4) * (K^8 * Z.card) := by
  let I := P+P-(P+P)
  let J := (4:ℕ) • Z - (4:ℕ) • Z
  have hh (a b c d : ℤ) (ha : a ∈ Z) (hb : b ∈ Z) (hc : c ∈ Z) (hd : d ∈ Z) :
      a+b+(c+d) ∈ (4:ℕ) • Z := by
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
    exact mem_add.mpr ⟨_,mem_add.mpr ⟨a,ha,b,hb,rfl⟩,_,mem_add.mpr ⟨c,hc,d,hd,rfl⟩,rfl⟩
  have hcontain : (2:ℕ) • A - (2:ℕ) • A ⊆ I+J := by
    rw [two_nsmul]
    intro x hx
    obtain ⟨s,hs,t,ht,rfl⟩ := mem_sub.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
    obtain ⟨c,hc,d,hd,rfl⟩ := mem_add.mp ht
    obtain ⟨p,hp,u,hu,rfl⟩ := mem_add.mp (hsub ha)
    obtain ⟨q,hq,v,hv,rfl⟩ := mem_add.mp (hsub hb)
    obtain ⟨r,hr,w,hw,rfl⟩ := mem_add.mp (hsub hc)
    obtain ⟨s,hsP,z,hz,rfl⟩ := mem_add.mp (hsub hd)
    obtain ⟨a,haZ,b,hbZ,rfl⟩ := mem_sub.mp hu
    obtain ⟨c,hcZ,d,hdZ,rfl⟩ := mem_sub.mp hv
    obtain ⟨e,he,f,hf,rfl⟩ := mem_sub.mp hw
    obtain ⟨g,hg,h,hi,rfl⟩ := mem_sub.mp hz
    refine mem_add.mpr ⟨p+q-(r+s),?_,a+c+(f+h)-(b+d+(e+g)),?_,by omega⟩
    · exact mem_sub.mpr ⟨_,mem_add.mpr ⟨p,hp,q,hq,rfl⟩,_,mem_add.mpr ⟨r,hr,s,hsP,rfl⟩,rfl⟩
    · exact mem_sub.mpr ⟨_,hh a c f h haZ hcZ hf hi,_,hh b d e g hbZ hdZ he hg,rfl⟩
  have hI : I.card ≤ P.card^4 := by
    have hu : I.card ≤ (P+P).card*(P+P).card := by
      unfold I
      rw [sub_eq_add_neg]
      simpa only [card_neg] using piece_card_add_le (P+P) (-(P+P))
    exact hu.trans ((Nat.mul_le_mul (piece_card_add_le P P) (piece_card_add_le P P)).trans_eq (by ring))
  have hnat := (card_le_card hcontain).trans (piece_card_add_le I J)
  calc
    _ ≤ (I.card : ℚ≥0)*J.card := by exact_mod_cast hnat
    _ ≤ _ := mul_le_mul' (by exact_mod_cast hI) (piece_signed_growth Z hZ K hK 4 4)

end PSCC

