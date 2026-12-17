import PSCCTreeSpecialized
import PSCCPlacementCost
import PSCCGridParameters
import PSCCActualAlignment
import PSCCLocalTrial

namespace PSCC
open Finset MeasureTheory Filter
open scoped ENNReal Pointwise

attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] Classical.propDecidable

noncomputable def paperP₀ (K η : ℝ) : ℕ :=
  let lam₀ := η/(16*K)*η/4
  ⌈(2+Real.log (4/lam₀^2))/lam₀⌉₊

noncomputable def paperDepthC (K η : ℝ) : ℝ :=
  1/(100*(Real.log 4 + 2*Real.log 8 +
    2*(2*(paperP₀ K η:ℝ)*Real.log (η/K)⁻¹)+1))

/-- The non-random data for a fixed-threshold placement trial. The actual
    top-pattern sampling is deliberately applied after this data. -/
structure PaperTrialSetup (A C S Q : Family) (n K η : ℝ) where
  D : ℕ
  d : ℕ
  i₀ : Fin d
  m : Fin d → ℕ
  a : ℕ
  first : m i₀ = 2^D*a
  side : ∀ i, 2 ≤ m i
  dEq : d = ⌈Real.sqrt (Real.log n)⌉₊
  Dpos : 0 < D
  Hlo : paperDepthC K η * Real.log n / 2 < (2:ℝ)^D
  Mlo : η^(3/2:ℝ)*Real.sqrt n ≤ ∏ i, (m i:ℝ)
  Mhi : (∏ i, (m i:ℝ)) ≤ 2*η^(3/2:ℝ)*Real.sqrt n
  X : ℕ → Family
  X' : ℕ → Family
  T : ℕ → Family
  u : ℕ → ℤ
  initial : X 0 = Q
  xSub : ∀ j ≤ D, X j ⊆ Q
  root : n^(98/100:ℝ) ≤ (X D).card
  levels : ∀ j < D, X' j ⊆ X j ∧ (T j).card ≤ paperP₀ K η*(j+1) ∧
    X' j + T j ⊆ C ∧ X (j+1) = merged (X' j) (u j) ∧
    (((diff S (X' j)).filter (fails A (T j))).card:ℝ) ≤ n*Real.exp (-2*((j:ℝ)+1))
  alignMass : ∀ i, ENNReal.ofReal (Real.exp (-(1/100:ℝ)*Real.log n)) ≤
    (volume : Measure UnitAddCircle) (axisAlignment (fun j : Fin D => u j.val)
      (fun j => (firstPhase i₀ m i j.val:UnitAddCircle))
      (1/(100*(d:ℝ)*(D:ℝ)*(m i:ℝ))))
  alignAE : ∀ i, ∀ᵐ α ∂(alignedFrequency
    (axisAlignment (fun j : Fin D => u j.val)
      (fun j => (firstPhase i₀ m i j.val:UnitAddCircle))
      (1/(100*(d:ℝ)*(D:ℝ)*(m i:ℝ))))),
    α ∈ axisAlignment (fun j : Fin D => u j.val)
      (fun j => (firstPhase i₀ m i j.val:UnitAddCircle))
      (1/(100*(d:ℝ)*(D:ℝ)*(m i:ℝ)))

theorem paperDepthC_pos_le_one (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η ≤ 1) :
    0 < paperDepthC K η ∧ paperDepthC K η ≤ 1 := by
  have K0 : 0 < K := by linarith
  have a0 := div_pos hη K0
  have a1 := (div_le_one K0).mpr (hη1.trans hK)
  have b0 := Real.log_nonneg ((one_le_inv₀ a0).mpr a1)
  have l4 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have l8 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  unfold paperDepthC
  refine ⟨by positivity,?_⟩
  apply (div_le_one (by positivity)).mpr
  linarith only [l4,l8,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (paperP₀ K η)) b0]

/-- At fixed K and η, all the geometric, spectral and tree parameters
    needed to start a placement trial exist on a single eventual range. -/
theorem paper_trial_setup_eventually (K η : ℝ) (hK : 1 ≤ K) (hη : 0 < η) (hη1 : η < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (A C S Q W : Family), A.card = n → A.Nonempty → C ⊆ A →
      S.Nonempty → Q.Nonempty → W.Nonempty →
      (∀ s ∈ S, η*A.card ≤ reps C A s) →
      ((C-Q).card:ℝ) ≤ K*A.card →
      ((S-Q).card:ℝ) ≤ K*A.card →
      (A.card:ℝ)^(99/100:ℝ) ≤ Q.card →
      (A.card:ℝ)^(99/100:ℝ) ≤ W.card →
      ((Q+W).card:ℝ) ≤ 2*Q.card →
      Nonempty (PaperTrialSetup A C S Q (n:ℝ) K η) := by
  classical
  let c := paperDepthC K η
  let g := η^(3/2:ℝ)
  have gc : 0 < g := Real.rpow_pos_of_pos hη _
  have g1 : g ≤ 1 := Real.rpow_le_one hη.le hη1.le (by norm_num)
  obtain ⟨c0,c1⟩ := paperDepthC_pos_le_one K η hK hη hη1.le
  have nlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have Llim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp nlim
  have Tr := nlim.eventually (paper_tree_construct_fixed_eventually K η hK hη hη1.le)
  have Dep := nlim.eventually (paper_tree_depth_eventually c c0 c1)
  have Grid := Llim.eventually (balanced_grid_eventually g gc g1)
  have Al := Llim.eventually (grid_alignment_eventually (1/100) (by norm_num))
  filter_upwards [Tr,Dep,Grid,Al,eventually_ge_atTop (1:ℕ)] with n tr dep grid al hn
    A C S Q W hnA hA hCA hS hQ hW pop cWin sWin qSize wSize dbl
  let L := Real.log (n:ℝ)
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have L0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hn)
  have cNe : C.Nonempty := by
    obtain ⟨s,hs⟩ := hS
    have H := (mul_pos hη (Nat.cast_pos.mpr (card_pos.mpr hA))).trans_le (pop s hs)
    exact card_pos.mp (Nat.cast_pos.mp (H.trans_le (Nat.cast_le.mpr (card_filter_le _ _))))
  have Qcap : (Q.card:ℝ) ≤ K*(n:ℝ) := by
    obtain ⟨x,hx⟩ := cNe
    have HH : Q.card ≤ (C-Q).card := card_le_card_of_injOn (fun q => x-q)
      (fun q hq => mem_sub.mpr ⟨x,hx,q,hq,rfl⟩) (by intro a _ b _ he; dsimp at he; omega)
    rw [← hnA]
    exact (Nat.cast_le.mpr HH).trans cWin
  have diffEq : diff C Q = C-Q := by ext x; simp only [diff,mem_biUnion,mem_image,Finset.mem_sub]
  have ccap : ((diff C Q).card:ℝ) ≤ K*(n:ℝ) := by rw [diffEq,← hnA]; exact cWin
  have cp : (C.card:ℝ) ≤ n := by rw [← hnA]; exact Nat.cast_le.mpr (card_le_card hCA)
  obtain ⟨D,D0,Hlo,Hhi,Dlog⟩ := dep
  have Hcap : ((2^D:ℕ):ℝ) ≤ L := by
    push_cast
    exact Hhi.trans (mul_le_of_le_one_left L0 c1)
  obtain ⟨i₀,m,side,hdiv,Mlo,Mhi⟩ := grid (2^D) (by positivity) Hcap
  obtain ⟨a,ma⟩ := hdiv
  have nS : (A.card:ℝ) ≤ n := by rw [hnA]
  obtain ⟨X,X',T,u,x₀,xsub,xroot,levels,ind⟩ := tr A C Q W S D Hhi nS cp hS
    (by simpa only [hnA] using qSize) (by simpa only [hnA] using wSize)
    Qcap ccap (by simpa only [hnA] using pop) dbl
  obtain ⟨_,mass,supp⟩ := al D D0 Dlog i₀ m side (fun j => u j.val) ind
  have sq : Real.exp (L/2) = Real.sqrt n := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos np]
    congr 1
    change L/2 = L*(1/2)
    ring
  rw [sq] at Mlo Mhi
  refine ⟨⟨D,_,i₀,m,a,ma,fun i => (side i).1,rfl,D0,Hlo,?_,?_,X,X',T,u,x₀,xsub,xroot,levels,mass,supp⟩⟩
  · exact_mod_cast Mlo
  · exact_mod_cast Mhi

end PSCC
