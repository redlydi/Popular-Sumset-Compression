import PSCCLocalInputs
import PSCCUniformTree
import PSCCUniformGrid

namespace PSCC
open Finset MeasureTheory Filter
open scoped ENNReal Pointwise

attribute [local instance] Real.fact_zero_lt_one
attribute [local instance] Classical.propDecidable

theorem paper_trial_setup_uniform_eventually :
    ∀ᶠ n : ℕ in atTop, ∀ Δ : ℝ, (Real.log (n:ℝ))^(-2/17:ℝ) ≤ Δ → Δ ≤ 1 →
      let K := paperUniformK Δ
      let η := paperUniformEta Δ
      ∀ (A C S Q W : Family), A.card = n → A.Nonempty → C ⊆ A →
      S.Nonempty → Q.Nonempty → W.Nonempty →
      (∀ s ∈ S, η*A.card ≤ reps C A s) →
      ((C-Q).card:ℝ) ≤ K*A.card →
      ((S-Q).card:ℝ) ≤ K*A.card →
      (A.card:ℝ)^(99/100:ℝ) ≤ Q.card →
      (A.card:ℝ)^(99/100:ℝ) ≤ W.card →
      ((Q+W).card:ℝ) ≤ 2*Q.card →
      Nonempty (PaperTrialSetup A C S Q (n:ℝ) K η) := by
  classical
  have nlim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have Llim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp nlim
  have Tr := nlim.eventually paper_tree_construct_uniform_eventually
  have Dep := nlim.eventually uniform_tree_depth_and_forbidden_eventually
  have Grid := Llim.eventually uniform_balanced_grid_eventually
  have Al := Llim.eventually (grid_alignment_eventually (1/100) (by norm_num))
  filter_upwards [Tr,Dep,Grid,Al,eventually_ge_atTop (2:ℕ)] with n tr dep grid al hn
    Δ hlow hΔ
  intro K η A C S Q W hnA hA hCA hS hQ hW pop cWin sWin qSize wSize dbl
  let L := Real.log (n:ℝ)
  let c := paperDepthC K η
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have L0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have Lp : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have Δp : 0 < Δ := (Real.rpow_pos_of_pos Lp _).trans_le hlow
  have hK : 1 ≤ K := (le_div_iff₀ (sq_pos_of_pos Δp)).mpr (by nlinarith only [sq_nonneg (1-Δ),mul_nonneg Δp.le (sub_nonneg.mpr hΔ),hΔ])
  have hη : 0 < η := by unfold η paperUniformEta; positivity
  have hη1 : η ≤ 1 := by unfold η paperUniformEta; linarith
  obtain ⟨_,c1⟩ := paperDepthC_pos_le_one K η hK hη hη1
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
  obtain ⟨⟨D,D0,Hlo,Hhi⟩,_⟩ := dep Δ hlow hΔ
  have Hcap : ((2^D:ℕ):ℝ) ≤ L := by
    push_cast
    exact Hhi.trans (mul_le_of_le_one_left L0 c1)
  have Dlog : (D:ℝ) ≤ Real.log L / Real.log 2 := by
    have Hcap' : (2:ℝ)^D ≤ L := by exact_mod_cast Hcap
    have Hlog := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) D) Hcap'
    rw [Real.log_pow] at Hlog
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mpr Hlog
  obtain ⟨i₀,m,side,hdiv,Mlo,Mhi⟩ := grid Δ (2^D) hlow hΔ (by positivity) Hcap
  obtain ⟨a,ma⟩ := hdiv
  have nS : (A.card:ℝ) ≤ n := by rw [hnA]
  obtain ⟨X,X',T,u,x₀,xsub,xroot,levels,ind⟩ := tr Δ hlow hΔ A C Q W S D Hhi nS cp hS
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
