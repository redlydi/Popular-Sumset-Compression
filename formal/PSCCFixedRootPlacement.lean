import PSCCActualOutputMiss
import PSCCActualCost
import PSCCLocalTrial
import PSCCRunMeas

open Finset MeasureTheory
open scoped Pointwise
namespace PSCC

attribute [local instance] Real.fact_zero_lt_one

open Classical in
/-- Fixed-root normalized placement law on actual subsets of A. -/
theorem paper_fixed_root_placement_law {d : ℕ} (i₀ : Fin d)
    (m : Fin d → ℕ) (D a : ℕ) (hm : ∀ i, 2 ≤ m i) (hfirst : m i₀ = 2^D*a)
    (A C S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (hCA : C ⊆ A) (initial : X 0 ⊆ Q) (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (arrive : ∀ j < D, X' j+T j ⊆ C) (top : X D+T D ⊆ C)
    (bad : ∀ s ∈ S, ∀ j < D, ∀ y ∈ X' j, fails A (T j) (s-y) → s-y ∈ E j)
    (hX : (X D).Nonempty)
    (P K n : ℝ) (P0 : 0 ≤ P) (K0 : 0 ≤ K) (n0 : 0 ≤ n)
    (nonroot : ∀ j < D, ((T j).card:ℝ) ≤ P*((j:ℝ)+1))
    (targets : ((diff S Q).card:ℝ) ≤ K*n)
    (fail : ∀ j < D, ((E j).card:ℝ) ≤ n*Real.exp (-2*((j:ℝ)+1)))
    (r p : ℕ → ℝ) (Aalign : ℕ → Set UnitAddCircle) (q : Fin d → ℝ)
    (hr : ∀ i : Fin d, r i.val = (1/(m i:ℝ))/(100*(d:ℝ)))
    (r0 : ∀ i, 0 < r i) (r1 : ∀ i, r i ≤ 1) (p0 : ∀ i, 0 < p i)
    (hl : ∀ i, ENNReal.ofReal (p i) ≤ (volume : Measure UnitAddCircle) (Aalign i))
    (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, (D:ℝ)*q i ≤ r i.val)
    (alignment : ∀ i : Fin d, ∀ᵐ α ∂(alignedFrequency (Aalign i.val)),
      ∀ j < D, ‖(u j) • α - ((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i)
    (ε : ℝ) (hε : (∑ i ∈ range d, 9*(d:ℝ)^2/(((X D).card:ℝ)*(∏ j ∈ range d, r j)/2)/p i) ≤ ε) :
    let M : ℝ := ∏ i, (m i:ℝ)
    ∃ w : ↥A.powerset → ℝ, (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      fExp univ w (fun z => (z.val.card:ℝ)) ≤
        (((T D).card:ℝ)/(2:ℝ)^D+4*P)*M+
          Real.exp (1/25)*n/M*(K+2/(1-2*Real.exp (-2))) ∧
      ∀ s ∈ S, fExp univ w (fun z => missIndicator z.val s) ≤
        ε+2*(((X D).filter (fun x => fails A (T D) (s-x))).card:ℝ)/((X D).card:ℝ) := by
  classical
  intro M
  let G := Fin d → UnitAddCircle
  let Ω := PlacementSample d (X D)
  let μ := Measure.pi (fun i : Fin d => alignedFrequency (Aalign i.val))
  letI : MeasurableSpace (RootSeed (X D)) := ⊤
  letI : MeasurableSpace Family := ⊤
  letI : MeasurableSingletonClass Family := ⟨fun _ => trivial⟩
  letI : MeasurableSpace ↥A.powerset := ⊤
  let ν : Measure G := volume
  let σ : Measure Ω := ((μ.prod ν).prod ν).prod (rootSeedLaw (X D))
  have hAN (i : Fin d) : (volume : Measure UnitAddCircle) (Aalign i.val) ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (p0 _)).trans_le (hl _))
  letI (i : Fin d) : IsProbabilityMeasure (alignedFrequency (Aalign i.val)) :=
    alignedFrequency_probability _ (hAN i)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  letI : IsProbabilityMeasure ν := by
    change IsProbabilityMeasure (Measure.pi (fun _ : Fin d => (volume : Measure UnitAddCircle)))
    infer_instance
  letI : IsProbabilityMeasure (rootSeedLaw (X D)) := rootSeedLaw_probability _
  letI : IsProbabilityMeasure σ := by dsimp [σ]; infer_instance
  let d0 : 0 < d := (Nat.zero_le i₀.val).trans_lt i₀.isLt
  have hm0 (i : Fin d) : 0 < m i := (by decide : 0 < 2).trans_le (hm i)
  let v (i : Fin d) : ℝ := (1/(m i:ℝ))/(100*(d:ℝ))
  have vEq : (fun i : Fin d => r i.val) = v := funext hr
  have hW (i : Fin d) : 0 ≤ 1/(m i:ℝ)+4*r i.val ∧ 1/(m i:ℝ)+4*r i.val ≤ 1 := by
    have m2 : (2:ℝ) ≤ m i := by exact_mod_cast hm i
    have dr : (1:ℝ) ≤ d := by exact_mod_cast d0
    have b : 1/(m i:ℝ) ≤ 1/2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) m2
    have c := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/(m i:ℝ))
      (by norm_num : (0:ℝ) < 100) (by linarith only [dr] : (100:ℝ) ≤ 100*d)
    rw [hr i]
    exact ⟨by positivity,by linarith only [b,c]⟩
  let out (z : Ω) := paperPlacementList i₀ m D a A S Q (X D) E T u
    (fun i => r i.val) z.1.1.1 z.1.1.2 z.1.2 z.2
  have mo : Measurable out := paperPlacementList_measurable i₀ m D a A S Q (X D) E T u _ hW
  let outSub (z : Ω) : ↥A.powerset :=
    ⟨out z,mem_powerset.mpr
      (paperPlacementList_subset i₀ m D a A C S Q X X' E T u _ _ _ _ _ hCA sub link arrive top)⟩
  have ms : Measurable outSub := by
    refine measurable_to_countable' fun b => ?_
    have eq : {z : Ω | outSub z = b} = out ⁻¹' ({b.val} : Set Family) := by
      ext z
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    change MeasurableSet {z : Ω | outSub z = b}
    rw [eq]
    exact (MeasurableSet.singleton b.val).preimage mo
  obtain ⟨w, hw, hn, law⟩ := placement_law_of_measurable_list σ A outSub ms
  refine ⟨w,hw,hn,?_,?_⟩
  · rw [law (fun z => (z.card:ℝ))]
    change (∫ z, ((out z).card:ℝ) ∂σ) ≤ _
    simp only [out,vEq]
    exact paperPlacementList_mean_size i₀ m D a hfirst hm A C S Q X X' E T u
      hCA sub link arrive top P K n P0 K0 n0 nonroot targets fail μ
  · intro s hs
    rw [law (fun z => missIndicator z s)]
    let badTop := (X D).filter (fun x => fails A (T D) (s-x))
    have align : ∀ᵐ α ∂μ, ∀ i, ∀ j < D,
      ‖(u j) • α i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i := by
      exact ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (μ := fun j : Fin d => alignedFrequency (Aalign j.val)) (i := i)).eventually (alignment i))
    letI : ∀ i : Fin d, MeasurableSpace (Fin (if i=i₀ then a else m i)) := fun _ => ⊤
    letI (i : Fin d) : MeasurableSingletonClass (Fin (if i=i₀ then a else m i)) :=
      ⟨fun _ => trivial⟩
    let block := torusBlockIndex i₀ m (2^D) a (by positivity) hm0 hfirst
    have mb : Measurable block := torusBlockIndex_measurable i₀ m (2^D) a (by positivity) hm0 hfirst
    let vBlock (b : TorusBlocks i₀ m a) (i : ℕ) :=
      if hi : i < d then torusBlockOrigin i₀ m (2^D) a b ⟨i,hi⟩ else 0
    have vb (b : TorusBlocks i₀ m a) (i : Fin d) : vBlock b i.val =
      torusBlockOrigin i₀ m (2^D) a b i := by simp [vBlock, i.isLt]
    have veq (b : TorusBlocks i₀ m a) : (fun i : Fin d => vBlock b i.val) =
      torusBlockOrigin i₀ m (2^D) a b := funext (vb b)
    have mMiss : Measurable (fun z : Ω => missIndicator (out z) s) :=
      (measurable_of_countable (fun B : Family => missIndicator B s)).comp mo
    have H := paper_placement_output_miss i₀ m D a hm0 hfirst A S Q X X' E T u
      (fun i => r i.val) q q0 hq μ align initial sub link bad s hs mMiss
    have J := paper_actual_selected_block_axis_miss (X D) badTop hX s r p Aalign d0
      r0 r1 p0 hl block vBlock (fun b => mb (MeasurableSet.singleton b))
    simp only [veq] at J
    have intr : X D ∩ badTop = badTop := inter_eq_right.mpr (filter_subset _ _)
    rw [intr] at J
    exact H.trans (J.trans (add_le_add_right hε _))

end PSCC

