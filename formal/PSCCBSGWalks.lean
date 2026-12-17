import PSCC
import PSCCEnergy
namespace PSCC
open Finset
open scoped BigOperators

def differencePairs (R : Family) (d : ℤ) : Finset (ℤ × ℤ) :=
  (R ×ˢ R).filter (fun p => p.1-p.2=d)

theorem differencePairs_card_le (R : Family) (d : ℤ) :
    (differencePairs R d).card ≤ R.card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  · intro p hp q hq he
    have h₁ := (mem_filter.mp hp).2
    have h₂ := (mem_filter.mp hq).2
    apply Prod.ext he
    omega

theorem differencePairs_total (R : Family) :
    ∑ d ∈ diff R R, (differencePairs R d).card = R.card^2 := by
  unfold differencePairs
  rw [← card_eq_sum_card_fiberwise
    (f := fun p : ℤ × ℤ => p.1-p.2) (s := R ×ˢ R) (t := diff R R) (by
      intro p hp
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      exact mem_biUnion.mpr ⟨_,hl,mem_image.mpr ⟨_,hr,rfl⟩⟩)]
  rw [card_product, pow_two]

/-- At the manuscript's threshold α n, energy >2αn³ yields αn²
heavy edges, and the set of heavy labels has size at most n/α. -/
theorem energy_extract_heavy (R A : Family) (sub : R ⊆ A) (α : ℝ)
    (ha : 0 < α) (hA : A.Nonempty)
    (energy : 2*α*(A.card : ℝ)^3 <
      ∑ d ∈ diff R R, ((differencePairs R d).card : ℝ)^2) :
    let P := (diff R R).filter fun d => α*A.card ≤ ((differencePairs R d).card : ℝ)
    α*(A.card : ℝ)^2 ≤ ∑ d ∈ P, ((differencePairs R d).card : ℝ) ∧
      (P.card : ℝ) ≤ (A.card : ℝ)/α := by
  intro P
  let D := diff R R
  let n : ℝ := A.card
  let f := fun d => ((differencePairs R d).card : ℝ)
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  have hf (d : ℤ) : 0 ≤ f d := Nat.cast_nonneg _
  have hfn (d : ℤ) : f d ≤ n := by
    change ((differencePairs R d).card : ℝ) ≤ A.card
    exact_mod_cast (differencePairs_card_le R d).trans (card_le_card sub)
  have hmass : ∑ d ∈ D, f d ≤ n^2 := by
    have hh : ∑ d ∈ D, f d = (R.card : ℝ)^2 := by
      dsimp [D,f]
      exact_mod_cast differencePairs_total R
    rw [hh]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by dsimp [n]; exact_mod_cast card_le_card sub) 2
  have hheavy : ∑ d ∈ P, f d ≤ n^2 := by
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ => hf d)).trans hmass
  have hsplit : ∑ d ∈ D, f d ^ 2 ≤ α*n*(∑ d ∈ D, f d) +
      n*(∑ d ∈ P, f d) := by
    calc
      _ ≤ ∑ d ∈ D, (α*n*f d + n*(if α*n ≤ f d then f d else 0)) := by
        apply sum_le_sum
        intro d _
        by_cases hd : α*n ≤ f d
        · rw [if_pos hd,pow_two]
          exact (mul_le_mul_of_nonneg_right (hfn d) (hf d)).trans
            (le_add_of_nonneg_left (mul_nonneg (mul_nonneg ha.le hn.le) (hf d)))
        · rw [if_neg hd,mul_zero,add_zero,pow_two]
          exact mul_le_mul_of_nonneg_right (lt_of_not_ge hd).le (hf d)
      _ = _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
  refine ⟨?_,?_⟩
  · change α*n^2 ≤ ∑ d ∈ P, f d
    apply le_of_not_gt
    intro h
    have hm := mul_le_mul_of_nonneg_left hmass (mul_nonneg ha.le hn.le)
    have hh := mul_lt_mul_of_pos_left h hn
    change 2*α*n^3 < ∑ d ∈ D, f d ^ 2 at energy
    nlinarith
  · change (P.card : ℝ) ≤ n/α
    apply (le_div_iff₀ ha).mpr
    have hh : (P.card : ℝ)*(α*n) ≤ ∑ d ∈ P, f d := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum (fun d hd => (mem_filter.mp hd).2)
    apply le_of_mul_le_mul_right _ hn
    calc
      _ = (P.card : ℝ)*(α*n) := by ring
      _ ≤ _ := hh.trans (hheavy.trans_eq (by ring))

theorem heavy_edges_card (R P : Family) :
    (((R ×ˢ R).filter fun xy => xy.1-xy.2 ∈ P).card) =
      ∑ d ∈ P, (differencePairs R d).card := by
  let G := (R ×ˢ R).filter fun xy => xy.1-xy.2 ∈ P
  have hm : G.toSet.MapsTo (fun xy : ℤ × ℤ => xy.1-xy.2) P := by
    intro xy hx
    exact (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm]
  apply sum_congr rfl
  intro d hd
  congr 1
  ext p
  simp only [G,differencePairs,mem_filter]
  constructor
  · rintro ⟨⟨hp,_⟩,he⟩
    exact ⟨hp,he⟩
  · rintro ⟨hp,he⟩
    exact ⟨⟨hp,he.symm ▸ hd⟩,he⟩

/-- A walk is stored by its three internal vertices (y,z,y').
The endpoints are chosen once per difference d: x(d) and x(d)-d. -/
def energyWalkLabels (x d : ℤ) (p : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (x-p.1,p.2.1-p.1,p.2.1-p.2.2,x-d-p.2.2)

theorem energy_four_labels_bound (D P : Family) (x : ℤ → ℤ)
    (walks : ℤ → Finset (ℤ × ℤ × ℤ))
    (edges : ∀ d ∈ D, ∀ p ∈ walks d,
      (energyWalkLabels (x d) d p).1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.2.1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.2.2 ∈ P) :
    ∑ d ∈ D, (walks d).card ≤ P.card^4 := by
  classical
  rw [← card_sigma, show P.card^4 = (P ×ˢ (P ×ˢ (P ×ˢ P))).card by
    simp only [card_product]; ring]
  apply card_le_card_of_injOn
    (fun p : Sigma (fun _ : ℤ => ℤ × ℤ × ℤ) => energyWalkLabels (x p.1) p.1 p.2)
  · intro p hp
    obtain ⟨hd,hp'⟩ := mem_sigma.mp hp
    obtain ⟨a,b,c,d⟩ := edges p.1 hd p.2 hp'
    exact mem_product.mpr ⟨a,mem_product.mpr ⟨b,mem_product.mpr ⟨c,d⟩⟩⟩
  · rintro ⟨d,y,z,w⟩ _ ⟨d',y',z',w'⟩ _ he
    have h1 := congrArg Prod.fst he
    have h2 := congrArg (fun q : ℤ × ℤ × ℤ × ℤ => q.2.1) he
    have h3 := congrArg (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.1) he
    have h4 := congrArg (fun q : ℤ × ℤ × ℤ × ℤ => q.2.2.2) he
    dsimp [energyWalkLabels] at h1 h2 h3 h4
    have hd : d = d' := by omega
    subst d'
    have hy : y = y' := by omega
    have hz : z = z' := by omega
    have hw : w = w' := by omega
    subst y'; subst z'; subst w'
    rfl

theorem energy_walks_bound_difference (D P : Family) (x : ℤ → ℤ)
    (walks : ℤ → Finset (ℤ × ℤ × ℤ)) (L : ℝ)
    (large : ∀ d ∈ D, L ≤ ((walks d).card : ℝ))
    (edges : ∀ d ∈ D, ∀ p ∈ walks d,
      (energyWalkLabels (x d) d p).1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.2.1 ∈ P ∧
      (energyWalkLabels (x d) d p).2.2.2 ∈ P) :
    (D.card : ℝ)*L ≤ (P.card : ℝ)^4 := by
  calc
    _ = ∑ _d ∈ D, L := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((walks d).card : ℝ) := sum_le_sum large
    _ ≤ _ := by exact_mod_cast energy_four_labels_bound D P x walks edges

def energyWalksThrough (U : Family) (L R : ℤ → Family) : Finset (ℤ × ℤ × ℤ) :=
  U.biUnion fun z => ((L z) ×ˢ (R z)).image (fun p => (p.1,z,p.2))

theorem energyWalksThrough_card (U : Family) (L R : ℤ → Family) :
    (energyWalksThrough U L R).card = ∑ z ∈ U, (L z).card * (R z).card := by
  unfold energyWalksThrough
  rw [card_biUnion]
  · apply sum_congr rfl
    intro z _
    rw [card_image_of_injOn,card_product]
    intro p _ q _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg (fun r : ℤ × ℤ × ℤ => r.2.2) h
    exact Prod.ext h₁ h₂
  · intro z _ z' _ hne
    apply disjoint_left.mpr
    intro p hp hp'
    obtain ⟨xz,_,hz⟩ := mem_image.mp hp
    obtain ⟨xz',_,hz'⟩ := mem_image.mp hp'
    exact hne (congrArg (fun r : ℤ × ℤ × ℤ => r.2.1) (hz.trans hz'.symm))

theorem energyWalksThrough_lower (U : Family) (L R : ℤ → Family) (t : ℝ)
    (ht : 0 ≤ t) (hL : ∀ z ∈ U, t ≤ ((L z).card : ℝ))
    (hR : ∀ z ∈ U, t ≤ ((R z).card : ℝ)) :
    (U.card : ℝ)*t^2 ≤ ((energyWalksThrough U L R).card : ℝ) := by
  rw [energyWalksThrough_card]
  push_cast
  calc
    _ = ∑ _z ∈ U, t^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun z hz => by
      rw [pow_two]
      exact mul_le_mul (hL z hz) (hR z hz) ht (Nat.cast_nonneg _))

theorem energy_bsg_common_neighbor_bound (D P : Family) (x : ℤ → ℤ)
    (U : ℤ → Family) (nbr : ℤ → Family) (c t : ℝ)
    (ht : 0 ≤ t) (hU : ∀ d ∈ D, c ≤ ((U d).card : ℝ))
    (hL : ∀ d ∈ D, ∀ z ∈ U d, t ≤ (((nbr (x d) ∩ nbr z).card : ℝ)))
    (hR : ∀ d ∈ D, ∀ z ∈ U d, t ≤ (((nbr z ∩ nbr (x d-d)).card : ℝ)))
    (edge : ∀ a y, y ∈ nbr a → a-y ∈ P) :
    (D.card : ℝ)*(c*t^2) ≤ (P.card : ℝ)^4 := by
  let L := fun d z => nbr (x d) ∩ nbr z
  let R := fun d z => nbr z ∩ nbr (x d-d)
  let W := fun d => energyWalksThrough (U d) (L d) (R d)
  apply energy_walks_bound_difference D P x W (c*t^2)
  · intro d hd
    exact (mul_le_mul_of_nonneg_right (hU d hd) (sq_nonneg t)).trans
      (energyWalksThrough_lower (U d) (L d) (R d) t ht (hL d hd) (hR d hd))
  · intro d _ p hp
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hp
    obtain ⟨⟨y,y'⟩,hprod,rfl⟩ := mem_image.mp hz
    obtain ⟨hleft,hright⟩ := mem_product.mp hprod
    obtain ⟨hxy,hzy⟩ := mem_inter.mp hleft
    obtain ⟨hzy',hxy'⟩ := mem_inter.mp hright
    exact ⟨edge _ _ hxy,edge _ _ hzy,edge _ _ hzy',edge _ _ hxy'⟩

theorem energy_prune_bad_pairs {T : Type*} [DecidableEq T] (U : Finset T)
    (bad : T → T → Prop) [DecidableRel bad] (hne : U.Nonempty)
    (budget : (∑ x ∈ U, (((U.filter (bad x)).card) : ℝ)) ≤ (U.card : ℝ)^2/16) :
    ∃ X ⊆ U, 3*(U.card : ℝ)/4 ≤ (X.card : ℝ) ∧
      ∀ x ∈ X, ∀ y ∈ X,
        (U.card : ℝ)/2 ≤ ((U.filter fun z => ¬bad x z ∧ ¬bad y z).card : ℝ) := by
  classical
  let n : ℝ := U.card
  let J := U.filter (fun x => n/4 < ((U.filter (bad x)).card : ℝ))
  let X := U \ J
  have hn : 0 < n := by
    change (0 : ℝ) < U.card
    exact_mod_cast card_pos.mpr hne
  have hJ : (J.card : ℝ) ≤ n/4 := by
    have hh : (J.card : ℝ)*(n/4) ≤ ∑ x ∈ J, ((U.filter (bad x)).card : ℝ) := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun x hx => (mem_filter.mp hx).2.le)
    have hsum : (∑ x ∈ J, ((U.filter (bad x)).card : ℝ)) ≤ n^2/16 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans budget
    apply le_of_mul_le_mul_right _ (by positivity : 0 < n/4)
    exact (hh.trans hsum).trans_eq (by ring)
  refine ⟨X,sdiff_subset,?_,?_⟩
  · have hh : (X.card : ℝ) + J.card = n := by
      rw [← Nat.cast_add]
      dsimp [n]
      exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ _)
    linarith
  · intro x hx y hy
    let Bx := U.filter (bad x)
    let By := U.filter (bad y)
    let Z := U.filter (fun z => ¬bad x z ∧ ¬bad y z)
    have hbx : (Bx.card : ℝ) ≤ n/4 :=
      le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩))
    have hby : (By.card : ℝ) ≤ n/4 :=
      le_of_not_gt (fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩))
    have hsub : U ⊆ Z ∪ (Bx ∪ By) := by
      intro z hz
      by_cases h₁ : bad x z
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hz,h₁⟩))
      by_cases h₂ : bad y z
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hz,h₂⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h₁,h₂⟩)
    have hcount : U.card ≤ Z.card+(Bx.card+By.card) :=
      (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_union_le _ _) _))
    have hh : n ≤ (Z.card : ℝ)+(Bx.card+By.card : ℝ) := by
      dsimp [n]
      exact_mod_cast hcount
    change n/2 ≤ (Z.card : ℝ)
    linarith

theorem energy_choose_neighborhood (A : Family) (hA : A.Nonempty)
    (nbr : ℤ → Family) (inside : ∀ y ∈ A, nbr y ⊆ A)
    (α τ : ℝ) (ha : 0 ≤ α) (ht : 0 ≤ τ)
    (mass : α*(A.card : ℝ)^2 ≤ ∑ y ∈ A, ((nbr y).card : ℝ))
    (bad : ℤ → ℤ → Prop) [DecidableRel bad]
    (pairs : ∀ x ∈ A, ∀ z ∈ A, bad x z →
      (((A.filter fun y => x ∈ nbr y ∧ z ∈ nbr y).card : ℝ)) ≤ τ*A.card) :
    ∃ y ∈ A,
      (α^2-16*τ)*(A.card : ℝ)^2 ≤ ((nbr y).card : ℝ)^2 -
        16*(∑ x ∈ nbr y, (((nbr y).filter (bad x)).card : ℝ)) := by
  classical
  let n : ℝ := A.card
  let f := fun y => ((nbr y).card : ℝ)
  let Q := (A ×ˢ A).filter (fun p => bad p.1 p.2)
  let g := fun y => ∑ x ∈ nbr y, (((nbr y).filter (bad x)).card : ℝ)
  let ind := fun (y : ℤ) (p : ℤ × ℤ) => if p.1 ∈ nbr y ∧ p.2 ∈ nbr y then (1:ℝ) else 0
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  have hg (y : ℤ) (hy : y ∈ A) : g y = ∑ p ∈ Q, ind y p := by
    unfold ind
    rw [sum_boole]
    have hset : Q.filter (fun p => p.1 ∈ nbr y ∧ p.2 ∈ nbr y) =
        ((nbr y) ×ˢ (nbr y)).filter (fun p => bad p.1 p.2) := by
      ext p
      simp only [Q,mem_filter,mem_product]
      constructor
      · rintro ⟨⟨_,hb⟩,hp⟩
        exact ⟨hp,hb⟩
      · rintro ⟨⟨h₁,h₂⟩,hb⟩
        exact ⟨⟨⟨inside y hy h₁,inside y hy h₂⟩,hb⟩,h₁,h₂⟩
    rw [hset]
    have hfib : (((nbr y) ×ˢ (nbr y)).filter (fun p => bad p.1 p.2)).card =
        ∑ x ∈ nbr y, ((nbr y).filter (bad x)).card := by
      have he := card_eq_sum_card_fiberwise
        (f := Prod.fst) (s := ((nbr y) ×ˢ (nbr y)).filter (fun p => bad p.1 p.2))
        (t := nbr y) (by intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1)
      rw [he]
      apply sum_congr rfl
      intro x hx
      symm
      refine card_bij (fun z _ => (x,z)) ?_ ?_ ?_
      · intro z hz
        obtain ⟨hz,hb⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,hb⟩,rfl⟩
      · intro a _ b _ he
        exact congrArg Prod.snd he
      · rintro ⟨a,b⟩ hp
        obtain ⟨hp,ha⟩ := mem_filter.mp hp
        change a = x at ha
        subst a
        obtain ⟨hp,hb⟩ := mem_filter.mp hp
        exact ⟨b,mem_filter.mpr ⟨(mem_product.mp hp).2,hb⟩,rfl⟩
    unfold g
    exact_mod_cast hfib.symm
  have hgsum : (∑ y ∈ A, g y) ≤ τ*n^3 := by
    calc
      _ = ∑ y ∈ A, ∑ p ∈ Q, ind y p := sum_congr rfl hg
      _ = ∑ p ∈ Q, ∑ y ∈ A, ind y p := sum_comm
      _ ≤ ∑ _p ∈ Q, τ*n := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hb⟩ := mem_filter.mp hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        unfold ind
        rw [sum_boole]
        exact pairs _ h₁ _ h₂ hb
      _ = (Q.card : ℝ)*(τ*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        have hQ : (Q.card : ℝ) ≤ n^2 := by
          have h := card_filter_le (A ×ˢ A) (fun p => bad p.1 p.2)
          rw [card_product, ← pow_two] at h
          dsimp [Q,n]
          exact_mod_cast h
        exact (mul_le_mul_of_nonneg_right hQ (by positivity)).trans_eq (by ring)
  have hsq : α^2*n^3 ≤ ∑ y ∈ A, f y ^ 2 := by
    have hc : (∑ y ∈ A, f y)^2 ≤ n*(∑ y ∈ A, (f y)^2) := by
      simpa [n] using sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) f
    have hm : (α*n^2)^2 ≤ (∑ y ∈ A, f y)^2 :=
      pow_le_pow_left₀ (mul_nonneg ha (sq_nonneg _)) mass 2
    apply le_of_mul_le_mul_left _ hn
    exact (by ring : n*(α^2*n^3)=(α*n^2)^2).le.trans (hm.trans hc)
  let score := fun y => (f y)^2-16*g y
  obtain ⟨y,hy,hym⟩ := exists_max_image A score hA
  refine ⟨y,hy,?_⟩
  change (α^2-16*τ)*n^2 ≤ score y
  have hb : ∑ v ∈ A, score v ≤ n*score y := by
    have hsum : ∑ v ∈ A, score v ≤ ∑ _v ∈ A, score y := sum_le_sum hym
    rwa [sum_const,nsmul_eq_mul] at hsum
  unfold score at hb
  rw [sum_sub_distrib,← mul_sum] at hb
  apply le_of_mul_le_mul_left _ hn
  change n*((α^2-16*τ)*n^2) ≤ n*(f y^2 - 16*g y)
  nlinarith

theorem energy_bsg_dense_extraction_inside (A P R : Family) (hA : A.Nonempty)
    (hRA : R ⊆ A) (col : ℤ → Family) (inside : ∀ y ∈ A, col y ⊆ R)
    (edge : ∀ y ∈ A, ∀ x ∈ col y, x-y ∈ P)
    (α : ℝ) (ha : 0 < α)
    (mass : α*(A.card : ℝ)^2 ≤ ∑ y ∈ A, ((col y).card : ℝ)) :
    ∃ X ⊆ R, 3*α*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
      ((diff X X).card : ℝ)*
        (α*(A.card : ℝ)/4 * ((α^2/100)*(A.card : ℝ))^2) ≤ (P.card : ℝ)^4 := by
  classical
  let n : ℝ := A.card
  let τ : ℝ := α^2/100
  let t := τ*n
  let nbr := fun x => A.filter (fun y => x ∈ col y)
  let bad := fun x z => (((nbr x ∩ nbr z).card : ℝ) < t)
  have heq (x z : ℤ) : nbr x ∩ nbr z = A.filter (fun y => x ∈ col y ∧ z ∈ col y) := by
    ext y
    simp [nbr]
    tauto
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  obtain ⟨y,hy,hu⟩ :=
    energy_choose_neighborhood A hA col (fun y hy => (inside y hy).trans hRA) α τ ha.le hτ mass bad (by
      intro x _ z _ hb
      rw [← heq]
      exact hb.le)
  let U := col y
  let G := fun x => ((U.filter (bad x)).card : ℝ)
  change (α^2-16*τ)*n^2 ≤ (U.card : ℝ)^2 - 16*(∑ x ∈ U, G x) at hu
  have hbase : (α*n/2)^2 ≤ (α^2-16*τ)*n^2 := by
    dsimp [τ]
    nlinarith [sq_nonneg (α*n)]
  have hsum : 0 ≤ ∑ x ∈ U, G x := sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hUsq : (α*n/2)^2 ≤ (U.card : ℝ)^2 := by linarith
  have hUcard : α*n/2 ≤ (U.card : ℝ) := le_of_pow_le_pow_left₀
    (by decide : (2 : ℕ) ≠ 0) (Nat.cast_nonneg _) hUsq
  have hU : U.Nonempty := by
    have hh := (show 0 < α*n/2 by positivity).trans_le hUcard
    exact card_pos.mp (by exact_mod_cast hh)
  have hbudget : ∑ x ∈ U, G x ≤ (U.card : ℝ)^2/16 := by
    have hpos : 0 ≤ (α*n/2)^2 := sq_nonneg _
    linarith
  obtain ⟨X,hXU,hXlarge,hXgood⟩ := energy_prune_bad_pairs U bad hU hbudget
  refine ⟨X,hXU.trans (inside y hy),by change 3*α*n/8 ≤ (X.card : ℝ); linarith,?_⟩
  let D := diff X X
  have hd (d : ℤ) (hd : d ∈ D) : ∃ a ∈ X, a-d ∈ X := by
    obtain ⟨a,ha,hd⟩ := mem_biUnion.mp hd
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    exact ⟨a,ha,by simpa only [sub_sub_cancel] using hb⟩
  let x := fun d => if hh : d ∈ D then Classical.choose (hd d hh) else 0
  have hx (d : ℤ) (hh : d ∈ D) : x d ∈ X ∧ x d-d ∈ X := by
    simpa only [x,dif_pos hh] using Classical.choose_spec (hd d hh)
  let inter := fun d => U.filter (fun z => ¬bad (x d) z ∧ ¬bad (x d-d) z)
  apply energy_bsg_common_neighbor_bound D P x inter nbr (α*n/4) t
    (mul_nonneg hτ hn.le)
  · intro d hd
    have hh := hXgood (x d) (hx d hd).1 (x d-d) (hx d hd).2
    change (U.card : ℝ)/2 ≤ ((inter d).card : ℝ) at hh
    linarith
  · intro d _ z hz
    exact le_of_not_gt (mem_filter.mp hz).2.1
  · intro d _ z hz
    rw [inter_comm]
    exact le_of_not_gt (mem_filter.mp hz).2.2
  · intro a y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    exact edge y h₁ a h₂

theorem energy_bsg_dense_extraction (A P : Family) (hA : A.Nonempty)
    (col : ℤ → Family) (inside : ∀ y ∈ A, col y ⊆ A)
    (edge : ∀ y ∈ A, ∀ x ∈ col y, x-y ∈ P)
    (α : ℝ) (ha : 0 < α)
    (mass : α*(A.card : ℝ)^2 ≤ ∑ y ∈ A, ((col y).card : ℝ)) :
    ∃ X ⊆ A, 3*α*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
      ((diff X X).card : ℝ)*
        (α*(A.card : ℝ)/4 * ((α^2/100)*(A.card : ℝ))^2) ≤ (P.card : ℝ)^4 :=
  energy_bsg_dense_extraction_inside A P A hA Subset.rfl col inside edge α ha mass

theorem energy_extract_bsg_piece (R A : Family) (sub : R ⊆ A) (α : ℝ)
    (ha : 0 < α) (hA : A.Nonempty)
    (energy : 2*α*(A.card : ℝ)^3 <
      ∑ d ∈ diff R R, ((differencePairs R d).card : ℝ)^2) :
    ∃ X ⊆ R, 3*α*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
      ((diff X X).card : ℝ)*
        (α*(A.card : ℝ)/4 * ((α^2/100)*(A.card : ℝ))^2) ≤ ((A.card : ℝ)/α)^4 := by
  let P := (diff R R).filter fun d => α*A.card ≤ ((differencePairs R d).card : ℝ)
  let E := (R ×ˢ R).filter (fun xy => xy.1-xy.2 ∈ P)
  let col := fun y => (E.filter (fun p => p.2 = y)).image Prod.fst
  obtain ⟨hl,hu⟩ := energy_extract_heavy R A sub α ha hA energy
  have hm : (∑ y ∈ A, ((col y).card : ℝ)) = E.card := by
    have hc (y : ℤ) : (col y).card = (E.filter (fun p => p.2 = y)).card := by
      apply card_image_of_injOn
      intro p hp q hq h
      exact Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    have hsum : E.card = ∑ y ∈ A, (E.filter (fun p => p.2 = y)).card :=
      card_eq_sum_card_fiberwise (by
        intro p hp
        exact sub ((mem_product.mp (mem_filter.mp hp).1).2))
    simp_rw [hc]
    exact_mod_cast hsum.symm
  have hmass : α*(A.card : ℝ)^2 ≤ ∑ y ∈ A, ((col y).card : ℝ) := by
    rw [hm, show E.card = ∑ d ∈ P, (differencePairs R d).card from heavy_edges_card R P]
    push_cast
    exact hl
  have hi : ∀ y ∈ A, col y ⊆ R := by
    intro y _ x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  have he : ∀ y ∈ A, ∀ x ∈ col y, x-y ∈ P := by
    intro y _ x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨hp,hy⟩ := mem_filter.mp hp
    rw [← hy]
    exact (mem_filter.mp hp).2
  obtain ⟨X,hXR,hsize,hdiff⟩ :=
    energy_bsg_dense_extraction_inside A P R hA sub col hi he α ha hmass
  exact ⟨X,hXR,hsize,hdiff.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 4)⟩

theorem energy_extract_small_doubling_piece (R A : Family) (sub : R ⊆ A) (α : ℝ)
    (ha : 0 < α) (hA : A.Nonempty)
    (energy : 2*α*(A.card : ℝ)^3 <
      ∑ d ∈ diff R R, ((differencePairs R d).card : ℝ)^2) :
    ∃ X ⊆ R, 3*α*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
      ((diff X X).card : ℝ) ≤ 120000*(X.card : ℝ)/α^10 := by
  obtain ⟨X,hXR,hsize,hdiff⟩ := energy_extract_bsg_piece R A sub α ha hA energy
  refine ⟨X,hXR,hsize,?_⟩
  let n : ℝ := A.card
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  let K := α*n/4 * ((α^2/100)*n)^2
  have hk : 0 < K := by dsimp [K]; positivity
  have hnum : ((diff X X).card : ℝ) ≤ 40000*n/α^9 := by
    calc
      _ ≤ (n/α)^4/K := (le_div_iff₀ hk).mpr hdiff
      _ = _ := by
        dsimp [K]
        field_simp [ha.ne', hn.ne']
        ring
  have hh := (le_div_iff₀ (pow_pos ha 9)).mp hnum
  have hf := mul_le_mul_of_nonneg_right hh ha.le
  apply (le_div_iff₀ (pow_pos ha 10)).mpr
  rw [pow_succ]
  calc
    _ = ((diff X X).card : ℝ)*α^9*α := by ring
    _ ≤ _ := hf.trans (by change 40000*n*α ≤ 120000*(X.card : ℝ); nlinarith)

def differenceEnergy (R : Family) : ℝ :=
  ∑ d ∈ diff R R, ((differencePairs R d).card : ℝ)^2

/-- Greedy source-only extraction, stopping precisely when the remainder
satisfies the prescribed energy threshold. -/
theorem energy_greedy_partition (A W : Family) (hA : A.Nonempty) (hWA : W ⊆ A)
    (α : ℝ) (ha : 0 < α) :
    ∃ (P : Finset Family) (R : Family),
      (↑P : Set Family).PairwiseDisjoint id ∧ Disjoint (P.biUnion id) R ∧
      P.biUnion id ∪ R = W ∧
      (∀ X ∈ P, 3*α*(A.card : ℝ)/8 ≤ (X.card : ℝ) ∧
        ((diff X X).card : ℝ) ≤ 120000*(X.card : ℝ)/α^10) ∧
      differenceEnergy R ≤ 2*α*(A.card : ℝ)^3 ∧
      (P.card : ℝ) ≤ 8/(3*α) := by
  classical
  let n : ℝ := A.card
  let lo := 3*α*n/8
  let cap := 2*α*n^3
  have hn : 0 < n := by
    change (0 : ℝ) < A.card
    exact_mod_cast card_pos.mpr hA
  have hlo : 0 < lo := by dsimp [lo]; positivity
  have aux (W : Family) (hWA : W ⊆ A) :
      ∃ (P : Finset Family) (R : Family),
        (↑P : Set Family).PairwiseDisjoint id ∧ Disjoint (P.biUnion id) R ∧
        P.biUnion id ∪ R = W ∧
        (∀ X ∈ P, lo ≤ (X.card : ℝ) ∧
          ((diff X X).card : ℝ) ≤ 120000*(X.card : ℝ)/α^10) ∧ differenceEnergy R ≤ cap := by
    induction W using Finset.strongInductionOn with
    | _ W ih =>
      by_cases h : differenceEnergy W ≤ cap
      · exact ⟨∅, W, by simp [h]⟩
      · obtain ⟨X,hXW,hXsmall,hXd⟩ :=
          energy_extract_small_doubling_piece W A hWA α ha hA (lt_of_not_ge h)
        have hXp : (0 : ℝ) < X.card := hlo.trans_le hXsmall
        have hXne : X.Nonempty := card_pos.mp (by exact_mod_cast hXp)
        have hproper : W \ X ⊂ W := by
          apply (ssubset_iff_of_subset sdiff_subset).mpr
          obtain ⟨x,hx⟩ := hXne
          exact ⟨x,hXW hx,fun hh => (mem_sdiff.mp hh).2 hx⟩
        obtain ⟨P,R,hpair,hdis,hunion,hsize,hR⟩ := ih _ hproper (sdiff_subset.trans hWA)
        have piecesSub (Y : Family) (hY : Y ∈ P) : Y ⊆ W \ X := by
          intro y hy
          rw [← hunion]
          exact mem_union_left _ (mem_biUnion.mpr ⟨Y,hY,hy⟩)
        have restSub : R ⊆ W \ X := by
          intro y hy
          rw [← hunion]
          exact mem_union_right _ hy
        refine ⟨insert X P,R,?_,?_,?_,?_,hR⟩
        · rw [coe_insert]
          exact hpair.insert (fun Y hY _ => disjoint_left.mpr
            (fun x hx hy => (mem_sdiff.mp (piecesSub Y hY hy)).2 hx))
        · rw [biUnion_insert, disjoint_union_left]
          exact ⟨disjoint_left.mpr (fun x hx hy => (mem_sdiff.mp (restSub hy)).2 hx),hdis⟩
        · rw [biUnion_insert,union_assoc,hunion]
          ext x
          simp only [id_eq,mem_union]
          constructor
          · rintro (hx | hx)
            · exact hXW hx
            · exact (mem_sdiff.mp hx).1
          · intro hx
            by_cases hxX : x ∈ X
            · exact Or.inl hxX
            · exact Or.inr (mem_sdiff.mpr ⟨hx,hxX⟩)
        · intro Y hY
          rcases mem_insert.mp hY with rfl | hY
          · exact ⟨hXsmall,hXd⟩
          · exact hsize Y hY
  obtain ⟨P,R,hpair,hdis,hunion,hsize,hR⟩ := aux W hWA
  refine ⟨P,R,hpair,hdis,hunion,hsize,hR,?_⟩
  have hmass : (P.card : ℝ)*lo ≤ n := by
    calc
      _ = ∑ _X ∈ P, lo := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ X ∈ P, (X.card : ℝ) := sum_le_sum (fun X hX => (hsize X hX).1)
      _ = ((P.biUnion id).card : ℝ) := by exact_mod_cast (card_biUnion hpair).symm
      _ ≤ n := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro a ha'
        apply hWA
        rw [← hunion]
        exact mem_union_left _ ha'
  apply (le_div_iff₀ (by positivity : 0 < 3*α)).mpr
  apply le_of_mul_le_mul_right _ hn
  dsimp [lo] at hmass
  nlinarith

theorem differencePairs_card_eq_overlap (R : Family) (d : ℤ) :
    (differencePairs R d).card = (R.filter fun a => a-d ∈ R).card := by
  symm
  refine card_bij (fun a _ => (a,a-d)) ?_ ?_ ?_
  · intro a ha
    obtain ⟨ha,hb⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,show a-(a-d)=d by omega⟩
  · intro a _ b _ he
    exact congrArg Prod.fst he
  · rintro ⟨a,b⟩ hb
    obtain ⟨hp,he⟩ := mem_filter.mp hb
    have hh : a-d=b := by dsimp at he; omega
    exact ⟨a,mem_filter.mpr ⟨(mem_product.mp hp).1,hh.symm ▸ (mem_product.mp hp).2⟩,
      Prod.ext rfl hh⟩

theorem residual_popular_difference_pool (A R : Family) (θ cap : ℝ)
    (hθ : 0 < θ) (hcap : differenceEnergy R ≤ cap) :
    ∃ P ⊆ diff R R, (P.card : ℝ) ≤ cap/θ^2 ∧
      ∀ s t : ℤ, θ ≤ (((residualPartners A R s) ∩ (residualPartners A R t)).card : ℝ) →
        s-t ∈ P := by
  let P := (diff R R).filter (fun d => θ ≤ ((differencePairs R d).card : ℝ))
  refine ⟨P, filter_subset _ _, energy_large_difference_bound (diff R R)
    (fun d => ((differencePairs R d).card : ℝ)) θ cap hθ hcap, ?_⟩
  intro s t h
  have hh : (((residualPartners A R s) ∩ (residualPartners A R t)).card : ℝ) ≤
      ((differencePairs R (s-t)).card : ℝ) := by
    rw [differencePairs_card_eq_overlap]
    exact_mod_cast residual_partner_intersection A R s t
  have hP := h.trans hh
  have hpos : (0 : ℝ) < (differencePairs R (s-t)).card := hθ.trans_le hP
  obtain ⟨p,hp⟩ := card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨h₁,h₂⟩ := mem_product.mp hp
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨p.1,h₁,mem_image.mpr ⟨p.2,h₂,he⟩⟩,hP⟩

end PSCC

