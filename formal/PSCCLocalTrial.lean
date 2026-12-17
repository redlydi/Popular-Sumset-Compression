import PSCCFixedAssembly

namespace PSCC
open Finset Filter
open scoped Pointwise

/-- What one randomized placement round must establish. Its law is on the
    finite family of possible output lists; the starting space can be
    continuous and pushed forward. -/
def LocalPlacementTrial : Prop :=
  ∀ (K η : ℝ), 1 ≤ K → 0 < η → η < 1 → ∃ D γ : ℝ, 0 < D ∧ 0 < γ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (A C T Q W : Family),
      A.card = n → A.Nonempty → C ⊆ A → T.Nonempty → Q.Nonempty → W.Nonempty →
      (∀ s ∈ T, η*A.card ≤ reps C A s) →
      ((C-Q).card:ℝ) ≤ K*A.card →
      ((T-Q).card:ℝ) ≤ K*A.card →
      ((A.card:ℝ)^(99/100:ℝ)) ≤ Q.card →
      ((A.card:ℝ)^(99/100:ℝ)) ≤ W.card →
      ((Q+W).card:ℝ) ≤ 2*Q.card →
      ∃ (w : ↥A.powerset → ℝ), (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
        fExp univ w (fun z => (z.val.card:ℝ)) ≤ D*Real.sqrt n ∧
        ∀ s ∈ T, fExp univ w (fun z => missIndicator z.val s) ≤ Real.exp (-γ*Real.log n)

/-- Exact kernel-checked reduction: a one-round bound is sufficient to
    obtain the local lemma, using only O(1/γ) independent rounds and
    a deterministic repair. -/
theorem local_cover_of_placement_trial (trial : LocalPlacementTrial) : LocalCover := by
  intro K η hK hη hη1
  obtain ⟨D,γ,D0,γ0,ev⟩ := trial K η hK hη hη1
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp ev
  let m := ⌈2/γ⌉₊
  let C₀ := (m:ℝ)*D+2*K
  let cap := max C₀ (Real.sqrt n₀)
  have C₀p : 0 < C₀ := by
    have KK : 0 < K := by linarith
    unfold C₀; positivity
  refine ⟨cap,C₀p.trans_le (le_max_left _ _),?_⟩
  intro A C T Q W hA hCA hT hQ hW pop cWin tWin qSize wSize dbl
  let n : ℝ := A.card
  have n1 : 1 ≤ n := by
    change (1:ℝ) ≤ (A.card:ℝ)
    exact_mod_cast (show 1 ≤ A.card from card_pos.mpr hA)
  have n0 : 0 < n := zero_lt_one.trans_le n1
  have full (s : ℤ) (hs : s ∈ T) : CoversSum A s := by
    have hp := (mul_pos hη n0).trans_le (pop s hs)
    obtain ⟨c,hc⟩ := card_pos.mp (Nat.cast_pos.mp hp)
    obtain ⟨hcC,hcA⟩ := mem_filter.mp hc
    exact ⟨c,hCA hcC,s-c,hcA,by omega⟩
  by_cases hn : n₀ ≤ A.card
  · obtain ⟨w,weight,unit,cost,miss⟩ :=
      h₀ A.card hn A C T Q W rfl hA hCA hT hQ hW pop cWin tWin qSize wSize dbl
    have targets : (T.card:ℝ) ≤ K*n := by
      obtain ⟨q,hq⟩ := hQ
      have hh : T.card ≤ (T-Q).card :=
        card_le_card_of_injOn (fun s => s-q)
          (fun s hs => mem_sub.mpr ⟨s,hs,q,hq,rfl⟩)
          (fun s _ t _ he => by change s-q=t-q at he; omega)
      exact (Nat.cast_le.mpr hh).trans tWin
    have mγ : 2 ≤ (m:ℝ)*γ := (div_le_iff₀ γ0).mp (Nat.le_ceil (2/γ))
    obtain ⟨V,hV,size,cover⟩ := repeat_cover_log_budget w A T Subtype.val
      (D*Real.sqrt n) K n γ (Real.exp (-γ*Real.log n)) m weight unit
      (fun z => mem_powerset.mp z.property) full cost miss n1 (Real.exp_nonneg _) le_rfl mγ targets
    have sq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.mpr n1
    have inv1 : 1/n ≤ Real.sqrt n := (div_le_one_of_le₀ n1 n0.le).trans sq1
    have H := mul_le_mul_of_nonneg_left inv1 (by linarith : 0 ≤ 2*K)
    have capB := mul_le_mul_of_nonneg_right (le_max_left C₀ (Real.sqrt n₀)) (Real.sqrt_nonneg n)
    have bound : (m:ℝ)*(D*Real.sqrt n)+2*K/n ≤ C₀*Real.sqrt n := by
      calc
        _ = (m:ℝ)*(D*Real.sqrt n)+2*K*(1/n) := by ring
        _ ≤ (m:ℝ)*(D*Real.sqrt n)+2*K*Real.sqrt n := add_le_add_left H _
        _ = _ := by unfold C₀; ring
    exact ⟨V,hV,size.trans (bound.trans capB),cover⟩
  · refine ⟨A,Subset.rfl,?_,full⟩
    have root : Real.sqrt n ≤ cap :=
      (Real.sqrt_le_sqrt (Nat.cast_le.mpr (le_of_not_ge hn))).trans (le_max_right C₀ _)
    change n ≤ cap*Real.sqrt n
    exact (Real.mul_self_sqrt n0.le).symm.le.trans (mul_le_mul_of_nonneg_right root (Real.sqrt_nonneg n))

theorem fixed_threshold_of_placement_trial (trial : LocalPlacementTrial) : FixedThreshold :=
  fixed_threshold_of_local_cover (local_cover_of_placement_trial trial)

end PSCC

namespace PSCC
open Finset MeasureTheory
open scoped ENNReal

/-- A measurable output list yields precisely the finite trial law needed
    for the repetition theorem. No distribution over all torus frequencies
    has to be represented by finite data. -/
theorem placement_law_of_measurable_list {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Family)
    (chooseList : Ω → ↥A.powerset) :
    letI : MeasurableSpace ↥A.powerset := ⊤
    Measurable chooseList →
    ∃ (w : ↥A.powerset → ℝ), (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ∀ f : Family → ℝ, fExp univ w (fun z => f z.val) = ∫ z, f (chooseList z).val ∂μ := by
  classical
  letI : MeasurableSpace ↥A.powerset := ⊤
  letI : MeasurableSingletonClass ↥A.powerset := ⟨fun _ => trivial⟩
  intro hchoose
  let ν := Measure.map chooseList μ
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hchoose.aemeasurable
  let w (z : ↥A.powerset) := ν.real {z}
  have integralEq (f : ↥A.powerset → ℝ) :
      fExp univ w f = ∫ z, f z ∂ν := by
    unfold fExp w
    symm
    have bound : Integrable f ν := by
      refine (integrable_const (∑ z, ‖f z‖)).mono'
        (measurable_of_countable f).aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun z =>
        single_le_sum (fun y _ => norm_nonneg (f y)) (mem_univ z)
    rw [integral_fintype f bound]
    rfl
  refine ⟨w,fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · simpa [fExp,Measure.real] using integralEq (fun _ => 1)
  · intro f
    exact (integralEq (fun z => f z.val)).trans
      (integral_map_of_stronglyMeasurable hchoose
        (measurable_of_countable (fun z : ↥A.powerset => f z.val)).stronglyMeasurable)

end PSCC
