import PSCCActualCount
import PSCCJointRoot
import PSCCBlockIndependence
import PSCCTreeRootLaw

open Finset MeasureTheory
namespace PSCC

attribute [local instance] Real.fact_zero_lt_one

noncomputable def paperBlockRootMiss {d : ℕ} (X bad : Family)
    (v r : Fin d → ℝ) (α β : Fin d → UnitAddCircle) : ℝ := by
  classical
  exact ∑ seed, rootWeight X seed * rootMiss X seed
    ⟨torusCandidateFamily X v r α β, mem_powerset.mpr (by
      unfold torusCandidateFamily; exact filter_subset _ _)⟩ (X ∩ bad)

theorem paperBlockRootMiss_measurable {d : ℕ} (X bad : Family)
    (v r : Fin d → ℝ) :
    Measurable (fun z : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle) =>
      paperBlockRootMiss X bad v r z.1 z.2) := by
  classical
  letI : MeasurableSpace ↥X.powerset := ⊤
  letI : MeasurableSingletonClass ↥X.powerset := ⟨fun _ => trivial⟩
  let P (z : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle)) (x : ℤ) :=
    torusFreqHom z.1 x + z.2 ∈ torusCandidateBox v r
  let g (U : ↥X.powerset) := ∑ seed, rootWeight X seed * rootMiss X seed U (X∩bad)
  have hg : Measurable g := measurable_of_countable g
  have hc := rootCandidates_measurable X P (fun x _ =>
    (torusCandidateBox_measurable v r).preimage
      ((((torusFreqHom_continuous x).measurable).comp measurable_fst).add measurable_snd))
  exact hg.comp hc

theorem paperBlockRootMiss_norm_le {d : ℕ} (X bad : Family)
    (v r : Fin d → ℝ) (α β : Fin d → UnitAddCircle) :
    ‖paperBlockRootMiss X bad v r α β‖ ≤ 1 := by
  unfold paperBlockRootMiss
  rw [Real.norm_of_nonneg]
  · calc
      _ ≤ ∑ seed, rootWeight X seed := by
        refine sum_le_sum fun seed _ => ?_
        unfold rootMiss
        split
        · simp
        · simpa using rootWeight_nonneg X seed
      _ = 1 := rootWeight_sum X
  · exact sum_nonneg fun seed _ => mul_nonneg (rootWeight_nonneg X seed)
      (by unfold rootMiss; split <;> norm_num)

/-- A single actual Haar run, after conditioning on its top pattern. Both
    biases are independent and uniform; the second draws the target block. -/
theorem paper_actual_selected_block_miss {d : ℕ} {ι : Type*} [Fintype ι]
    (μ : Measure (Fin d → UnitAddCircle)) [IsProbabilityMeasure μ]
    (X bad : Family) (hX : X.Nonempty) (s : ℤ) (r : Fin d → ℝ)
    (r0 : ∀ i, 0 < r i) (r1 : ∀ i, r i ≤ 1)
    (block : (Fin d → UnitAddCircle) → ι) (v : ι → Fin d → ℝ)
    (hm : ∀ i, MeasurableSet (block ⁻¹' {i})) (ε : ℝ)
    (count : ∀ i, (μ.prod volume).real
      {z : (Fin d → UnitAddCircle) × (Fin d → UnitAddCircle) |
        ((torusCandidateFamily X (v i) r z.1 z.2).card:ℝ) <
          (X.card:ℝ)*(∏ j, r j)/2} ≤ ε) :
    (∫ p : ((Fin d → UnitAddCircle) × (Fin d → UnitAddCircle)) ×
        (Fin d → UnitAddCircle),
      paperBlockRootMiss X bad (v (block (torusFreqHom p.1.1 s+p.1.2+p.2))) r p.1.1 p.1.2
        ∂((μ.prod volume).prod volume)) ≤ ε+2*((X∩bad).card:ℝ)/(X.card:ℝ) := by
  classical
  let G := Fin d → UnitAddCircle
  let ν : Measure G := volume
  letI : IsProbabilityMeasure ν := ⟨by
    dsimp [ν,G]
    rw [show (Set.univ : Set (Fin d → UnitAddCircle)) =
      Set.pi Set.univ (fun _ => Set.univ) by simp, volume_pi_pi]
    simp [AddCircle.measure_univ]⟩
  letI : ν.IsAddLeftInvariant := by dsimp [ν,G]; infer_instance
  let P := ∏ j, r j
  have hP : 0 < P := prod_pos fun j _ => r0 j
  have X0 : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hX
  let q := (X.card:ℝ)*P/2
  have q0 : 0 < q := by dsimp [q]; positivity
  let E (x : ℤ) : Set G := if x ∈ bad then Set.univ else ∅
  have mE (x : ℤ) : MeasurableSet (E x) := by unfold E; split <;> simp
  have prob (i : ι) : ν.real (torusCandidateBox (v i) r) = P := by
    change (volume : Measure G).real _ = _
    rw [Measure.real,torusCandidateBox_volume _ _ r1, ENNReal.toReal_prod]
    exact prod_congr rfl fun j _ => ENNReal.toReal_ofReal (r0 j).le
  have badEq (α : G) : X.filter (fun x => α ∈ E x) = X∩bad := by
    ext x
    by_cases hx : x ∈ bad <;> simp [E,hx]
  have zbase : Measurable (fun z : G × G => torusFreqHom z.1 s+z.2) :=
    ((torusFreqHom_continuous s).measurable.comp measurable_fst).add measurable_snd
  refine haar_bias_block_payoff_le (μ.prod ν) ν (fun z : G × G => torusFreqHom z.1 s+z.2)
    block (fun z i => paperBlockRootMiss X bad (v i) r z.1 z.2)
    zbase hm (fun i => paperBlockRootMiss_measurable X bad (v i) r) 1
    (fun z i => paperBlockRootMiss_norm_le X bad (v i) r z.1 z.2) _ ?_
  intro i
  have mass : (∑ x ∈ X, ν.real (torusCandidateBox (v i) r) * μ.real (E x)) =
      (2*((X∩bad).card:ℝ)/(X.card:ℝ))*q := by
    have e (x : ℤ) : μ.real (E x) = if x ∈ bad then 1 else 0 := by
      by_cases hx : x ∈ bad <;> simp [E,hx,Measure.real]
    simp_rw [prob i,e]
    rw [← mul_sum,sum_boole]
    rw [show X.filter (fun x => x ∈ bad) = X∩bad by ext x; simp]
    dsimp [q]
    field_simp
    ring
  have h := haar_joint_root_miss_bound μ ν X (fun x α => torusFreqHom α x)
    (fun _ => torusCandidateBox (v i) r) E
    (fun x _ => (torusFreqHom_continuous x).measurable)
    (fun _ _ => torusCandidateBox_measurable _ _) (fun x _ => mE x)
    q ε (2*((X∩bad).card:ℝ)/(X.card:ℝ)) q0 (count i) mass.le
  simpa only [badEq, paperBlockRootMiss, torusCandidateFamily] using h

/-- The selected-block miss bound with the actual conditioned-frequency
law and the coordinate failure budget already substituted. -/
theorem paper_actual_selected_block_axis_miss {d : ℕ} {ι : Type*} [Fintype ι]
    (X bad : Family) (hX : X.Nonempty) (s : ℤ)
    (r p : ℕ → ℝ) (A : ℕ → Set UnitAddCircle) (d0 : 0 < d)
    (r0 : ∀ i, 0 < r i) (r1 : ∀ i, r i ≤ 1) (p0 : ∀ i, 0 < p i)
    (hl : ∀ i, ENNReal.ofReal (p i) ≤ (volume : Measure UnitAddCircle) (A i))
    (block : (Fin d → UnitAddCircle) → ι) (v : ι → ℕ → ℝ)
    (hm : ∀ i, MeasurableSet (block ⁻¹' {i})) :
    let q := (X.card:ℝ)*(∏ j ∈ range d, r j)/2
    let ε := ∑ i ∈ range d, 9*(d:ℝ)^2/q/p i
    let μ := Measure.pi (fun i : Fin d => alignedFrequency (A i.val))
    (∫ z : ((Fin d → UnitAddCircle) × (Fin d → UnitAddCircle)) ×
        (Fin d → UnitAddCircle),
      paperBlockRootMiss X bad (fun i => v (block (torusFreqHom z.1.1 s+z.1.2+z.2)) i.val)
        (fun i => r i.val) z.1.1 z.1.2 ∂((μ.prod volume).prod volume)) ≤
      ε+2*((X∩bad).card:ℝ)/(X.card:ℝ) := by
  intro q ε μ
  have hAN (i : Fin d) : (volume : Measure UnitAddCircle) (A i.val) ≠ 0 :=
    ne_of_gt ((ENNReal.ofReal_pos.mpr (p0 _)).trans_le (hl _))
  letI (i : Fin d) : IsProbabilityMeasure (alignedFrequency (A i.val)) :=
    alignedFrequency_probability _ (hAN i)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have q0 : 0 < q := by
    have X0 : (0:ℝ) < X.card := by exact_mod_cast card_pos.mpr hX
    dsimp [q]
    exact div_pos (mul_pos X0 (prod_pos fun i _ => r0 i)) (by norm_num)
  refine paper_actual_selected_block_miss μ X bad hX s (fun i => r i.val) (fun i => r0 i.val)
    (fun i => r1 i.val) block (fun b i => v b i.val) hm ε ?_
  intro b
  rw [← prod_range]
  have z := torus_candidate_vector_count_failure X hX (v b) r p d d0 A r0 r1 p0 hl
  have cast (i : ℕ) : 0 ≤ 9*(d:ℝ)^2/q/p i :=
    div_nonneg (div_nonneg (by positivity) q0.le) (p0 i).le
  have hz : (∑ i ∈ range d, ENNReal.ofReal (9*(d:ℝ)^2/q/p i)) ≠ ⊤ := by simp
  have zz := ENNReal.toReal_mono hz z
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)] at zz
  simpa only [Measure.real, ENNReal.toReal_ofReal (cast _), ε] using zz

/-- Finite top-pattern averaging combines the conditional miss bound
with the normalized root-pattern law without changing its coefficient. -/
theorem paper_average_selected_block_miss {ι : Type*} (S : Finset ι)
    (w miss badFrac : ι → ℝ) (ε η : ℝ) (k : ℕ)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hn : ∑ i ∈ S, w i = 1)
    (hm : ∀ i ∈ S, miss i ≤ ε+2*badFrac i)
    (hb : ∑ i ∈ S, w i*badFrac i ≤ (4/3:ℝ)*Real.exp (-η*(k:ℝ))) :
    (∑ i ∈ S, w i*miss i) ≤ ε+(8/3:ℝ)*Real.exp (-η*(k:ℝ)) := by
  calc
    _ ≤ ∑ i ∈ S, w i*(ε+2*badFrac i) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hw i hi)
    _ = ε+2*(∑ i ∈ S, w i*badFrac i) := by
      simp only [mul_add,sum_add_distrib,← sum_mul,hn,one_mul]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith only [hb]

end PSCC


