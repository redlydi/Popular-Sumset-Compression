import PSCCFixedRootPlacement
import PSCCOuterTrial
import PSCCSetupLaws
import PSCCPlacementBudget

namespace PSCC
open Finset MeasureTheory Filter
open scoped ENNReal Pointwise

attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] Classical.propDecidable

/-- The actual one-run law in §§2–3, with all fixed-threshold parameters
    selected and all alignment, size and failure bounds used. -/
theorem paper_local_placement_trial : LocalPlacementTrial := by
  classical
  intro K η hK hη hη1
  let c := paperDepthC K η
  let P := paperP₀ K η
  let g := η^(3/2:ℝ)
  let b := Real.log (K/η)
  let γ := paperPlacementMissExponent η b
  let C₀ := paperPlacementSizeConstant K η c P
  let D₀ := max 1 C₀
  have K0 : 0 < K := by linarith
  have ηK : η ≤ K := hη1.le.trans hK
  have b0 : 0 ≤ b := Real.log_nonneg ((le_div_iff₀ hη).mpr (by simpa using ηK))
  have g0 : 0 < g := Real.rpow_pos_of_pos hη _
  have c0 := (paperDepthC_pos_le_one K η hK hη hη1.le).1
  obtain ⟨γ0,evMiss⟩ := placement_root_and_axis_failure_eventually η b hη b0
  refine ⟨D₀,γ,(zero_lt_one.trans_le (le_max_left _ _)),γ0,?_⟩
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have loglim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp lim
  filter_upwards [paper_trial_setup_eventually K η hK hη hη1,
    lim.eventually (placement_candidate_probability_eventually g g0),
    lim.eventually placement_axis_failure_sum_eventually,
    lim.eventually evMiss,
    lim.eventually (paper_root_length_lower_eventually K η hη ηK),
    loglim.eventually_ge_atTop (100:ℝ),eventually_ge_atTop (1:ℕ)]
    with n setup pLow axisSmall missSmall kLow L100 n1
      A C S Q W hnA hA hCA hS hQ hW pop cWin sWin qSize wSize dbl
  obtain ⟨data⟩ := setup A C S Q W hnA hA hCA hS hQ hW pop cWin sWin qSize wSize dbl
  let n' : ℝ := n
  let L := Real.log n'
  have np : 0 < n' := Nat.cast_pos.mpr (by omega)
  have hn1 : 1 ≤ n' := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast n1
  have ln0 : 0 ≤ L := Real.log_nonneg hn1
  let ε := n'^(-1/5:ℝ)
  let k := paperRootLength n' K η
  let F := diff C Q
  have diffEq (U : Family) : diff U Q = U-Q := by
    ext x; simp only [diff,mem_biUnion,mem_image,Finset.mem_sub]
  have pop' : ∀ s ∈ S, η*n' ≤ reps C A s := by simpa [n',hnA] using pop
  have cWin' : ((F.card:ℝ)) ≤ K*n' := by
    simpa [F,diffEq,n',hnA] using cWin
  have sWin' : ((diff S Q).card:ℝ) ≤ K*n' := by
    simpa [diffEq,n',hnA] using sWin
  have cLower : η*n' ≤ (C.card:ℝ) := by
    obtain ⟨s,hs⟩ := hS
    exact (pop' s hs).trans (Nat.cast_le.mpr (card_filter_le _ _))
  have Cne : C.Nonempty := card_pos.mp (Nat.cast_pos.mp ((mul_pos hη np).trans_le cLower))
  have Ccap : (C.card:ℝ) ≤ n' := by
    change (C.card:ℝ) ≤ (n:ℝ)
    rw [← hnA]
    exact Nat.cast_le.mpr (card_le_card hCA)
  have hden : (F.card:ℝ)*(η/K) ≤ C.card := by
    calc
      _ ≤ (K*n')*(η/K) := mul_le_mul_of_nonneg_right cWin' (by positivity)
      _ = η*n' := by field_simp [K0.ne']; ring
      _ ≤ _ := cLower
  let d := data.d
  let D := data.D
  let m := data.m
  let r (i : ℕ) := if hi : i < d then data.r ⟨i,hi⟩ else 1
  let αset (i : ℕ) := if hi : i < d then data.alignSet ⟨i,hi⟩ else Set.univ
  let p (_ : ℕ) := Real.exp (-(1/100:ℝ)*L)
  let pbox : ℝ := 1/(data.M*(100*(d:ℝ))^d)
  have hr (i : Fin d) : r i.val = data.r i := by simp [r,i.isLt]
  have αeq (i : Fin d) : αset i.val = data.alignSet i := by simp [αset,i.isLt]
  have hrr (i : ℕ) : 0 < r i ∧ r i ≤ 1 := by
    by_cases hi : i < d
    · rw [show r i = data.r ⟨i,hi⟩ by simp [r,hi]]
      exact (data.exact_candidate_mass (fun _ => 0)).1 ⟨i,hi⟩
    · simp [r,hi]
  have hpp (i : ℕ) : 0 < p i := Real.exp_pos _
  have hAA (i : ℕ) : ENNReal.ofReal (p i) ≤ (volume : Measure UnitAddCircle) (αset i) := by
    by_cases hi : i < d
    · simpa only [αset,dif_pos hi,p,L,n'] using data.alignMass ⟨i,hi⟩
    · simp only [αset,dif_neg hi]
      have hVol : (volume : Measure UnitAddCircle) Set.univ = 1 := by simp [AddCircle.measure_univ]
      rw [hVol]
      refine ENNReal.ofReal_le_one.mpr ?_
      dsimp [p,L,n']
      exact Real.exp_le_one_iff.mpr (by linarith only [ln0])
  have align (i : Fin d) : ∀ᵐ α ∂(alignedFrequency (αset i.val)),
      ∀ j < D, ‖data.u j • α - ((firstPhase data.i₀ m i j:ℝ):UnitAddCircle)‖ ≤ data.q i := by
    rw [αeq]
    filter_upwards [data.alignAE i] with α hα j hj
    exact hα ⟨j,hj⟩
  have pboxprod : (∏ j ∈ range d, r j) = pbox := by
    rw [prod_range]
    simpa only [hr] using (data.exact_candidate_mass (fun _ => 0)).2.1
  have mp : 0 < data.M := (mul_pos g0 (Real.sqrt_pos.mpr np)).trans_le data.Mlo
  have pboxlow : n'^(-55/100:ℝ) ≤ pbox := by
    have H := pLow data.M mp data.Mhi
    simpa only [pbox,d,data.dEq] using H
  have pmassR : p 0 = n'^(-1/100:ℝ) := by
    unfold p L
    rw [Real.rpow_def_of_pos np]
    congr 1
    ring
  have cap (U : Family) (hu : n'^(95/100:ℝ) ≤ U.card) :
      (∑ i ∈ range d, 9*(d:ℝ)^2/((U.card:ℝ)*(∏ j ∈ range d,r j)/2)/p i) ≤ ε := by
    have H := axisSmall U.card pbox hu pboxlow
    rw [pboxprod]
    change (∑ _i ∈ range d, 9*(d:ℝ)^2/((U.card:ℝ)*pbox/2)/p 0) ≤ _
    rw [sum_const,card_range,nsmul_eq_mul,pmassR]
    rw [← mul_div_assoc,← mul_div_assoc]
    simpa only [d,data.dEq,ε] using H
  obtain ⟨w,hw,sw,cost,miss⟩ := paper_average_root_trial A C S Q n' K η ε hη ηK np L100
    Cne Ccap hden pop' data (D₀*Real.sqrt n') (one := by
      dsimp only
      intro ptn pool
      let U := fibre C (data.X D) F ptn
      let Y := Function.update data.X D U
      let T := Function.update data.T D (patternEntries ptn)
      let E := fun j => (diff S (data.X' j)).filter (fails A (data.T j))
      have dne : (Y D).Nonempty := by
        have up : (0:ℝ) < U.card := (Real.rpow_pos_of_pos np _).trans_le pool
        simpa [Y] using (card_pos.mp (Nat.cast_pos.mp up))
      have hy : ∀ j < D, data.X' j ⊆ Y j := by
        intro j hj
        have H := (data.levels j hj).1
        simpa [Y,ne_of_lt hj] using H
      have hol : ∀ j < D, data.X' j + T j ⊆ C := by
        intro j hj
        have H := (data.levels j hj).2.2.1
        simpa [T,ne_of_lt hj] using H
      have lk : ∀ j < D, Y (j+1) ⊆ merged (data.X' j) (data.u j) := by
        intro j hj
        have H := (data.levels j hj).2.2.2.1
        by_cases he : j+1=D
        · have su : U ⊆ data.X D := filter_subset _ _
          simpa [Y,he] using su.trans (by rw [← H,he])
        · simpa [Y,he] using H.le
      have root : Y D + T D ⊆ C := by simpa [Y,T,U] using fibre_patternEntries_subset C (data.X D) F ptn
      have initial : Y 0 ⊆ Q := by
        have h : (0:ℕ) ≠ D := ne_of_lt data.Dpos
        rw [show Y 0 = data.X 0 from Function.update_of_ne h _ _,data.initial]
      have nonroot (j : ℕ) (hj : j < D) : ((T j).card:ℝ) ≤ (P:ℝ)*((j:ℝ)+1) := by
        have H := (data.levels j hj).2.1
        rw [show T j = data.T j by simp [T,ne_of_lt hj]]
        exact_mod_cast H
      have hh (i : Fin d) : r i.val = (1/(m i:ℝ))/(100*(d:ℝ)) := hr i
      obtain ⟨w,hw,sw,cw,mw⟩ :=
        paper_fixed_root_placement_law data.i₀ m D data.a data.side data.first
          A C S Q Y data.X' E T data.u hCA initial hy lk hol root
          (by
            intro s hs j hj x hX hx
            rw [show T j = data.T j by simp [T,ne_of_lt hj]] at hx
            exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨x,hX,rfl⟩⟩,hx⟩)
          dne P K n' (Nat.cast_nonneg _) K0.le np.le nonroot sWin'
          (fun j hj => (data.levels j hj).2.2.2.2) r p αset data.q hh
          (fun i => (hrr i).1) (fun i => (hrr i).2) hpp hAA data.q0
          (fun i => data.qSum i |>.trans_eq (hr i).symm)
          align ε (by simpa only [Y,Function.update_self] using cap U pool)
      have tc : (T D).card ≤ k := by simpa [T,k] using patternEntries_card ptn
      have cb := paper_placement_two_list_size K η c n' data.M P D hn1 hη ηK c0 data.Hlo data.Mlo data.Mhi
      have costB : (fExp univ w (fun z => (z.val.card:ℝ))) ≤ D₀*Real.sqrt n' := by
        have cs : ((T D).card:ℝ)/(2:ℝ)^D+4*(P:ℝ) ≤
            (k:ℝ)/(2:ℝ)^D+4*(P:ℝ) :=
          add_le_add_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr tc) (by positivity)) _
        have cww := cw.trans (add_le_add_right (mul_le_mul_of_nonneg_right cs mp.le)
          (Real.exp (1/25)*n'/data.M*(K+2/(1-2*Real.exp (-2)))))
        have cb' : ((k:ℝ)/(2:ℝ)^D+4*(P:ℝ))*data.M +
          Real.exp (1/25)*n'/data.M*(K+2/(1-2*Real.exp (-2))) ≤ C₀*Real.sqrt n' := by
          simpa only [C₀,c,k,P,show (1/25:ℝ)=4/100 by norm_num] using cb
        exact cww.trans (cb'.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (Real.sqrt_nonneg _)))
      exact ⟨w,hw,sw,costB,fun s hs => by
        simpa [Y,T,U,F,D,mul_div_assoc] using mw s hs⟩)
  refine ⟨w,hw,sw,cost,fun s hs => (miss s hs).trans ?_⟩
  have H := missSmall k (kLow)
  exact H.trans_eq (by rw [Real.rpow_def_of_pos np]; congr 1; ring)

/-- Fixed-threshold Popular Sumset Compression, checked on the actual
    construction of the manuscript. -/
theorem pscc_fixed_threshold_proved : FixedThreshold :=
  fixed_threshold_of_placement_trial paper_local_placement_trial

end PSCC
