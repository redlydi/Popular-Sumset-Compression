import PSCC
import PSCCBohrMultiplier
import PSCCBohrPhase
import PSCCSpectralPeel
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Fourier.ZMod

namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

def cyclicWave {N : ℕ} [NeZero N] (a x : ZMod N) : ℂ :=
  ZMod.stdAddChar (a*x)

theorem cyclicWave_add {N : ℕ} [NeZero N] (a x y : ZMod N) :
    cyclicWave a (x+y) = cyclicWave a x*cyclicWave a y := by
  unfold cyclicWave
  rw [mul_add,map_add_eq_mul]

theorem cyclicWave_conj {N : ℕ} [NeZero N] (a x : ZMod N) :
    conj (cyclicWave a x) = cyclicWave (-a) x := by
  unfold cyclicWave
  rw [neg_mul,map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle (a*x))).symm

theorem cyclicWave_norm {N : ℕ} [NeZero N] (a x : ZMod N) : ‖cyclicWave a x‖ = 1 := by
  simp [cyclicWave,ZMod.stdAddChar]

theorem cyclicWave_orthogonal {N : ℕ} [NeZero N] (a b : ZMod N) :
    (∑ x : ZMod N, conj (cyclicWave a x)*cyclicWave b x) =
      if a=b then (N:ℂ) else 0 := by
  simp_rw [cyclicWave_conj,cyclicWave,← map_add_eq_mul,← add_mul]
  split_ifs with h
  · subst b
    simp [ZMod.card]
  · have nz : -a+b ≠ 0 := by
      intro hz
      exact h (by linear_combination -hz)
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N nz)

def cyclicSynthesis {N : ℕ} [NeZero N] (c : ZMod N → ℂ) (x : ZMod N) :=
  ∑ a, c a*cyclicWave a x

/-- Exact shifted Parseval identity for the cyclic Fourier expansion. -/
theorem cyclicSynthesis_correlation {N : ℕ} [NeZero N]
    (c d : ZMod N → ℂ) (s : ZMod N) :
    (∑ x : ZMod N, conj (cyclicSynthesis c x)*cyclicSynthesis d (x-s)) =
      (N:ℂ)*∑ a, conj (c a)*d a*cyclicWave a (-s) := by
  classical
  unfold cyclicSynthesis
  simp_rw [map_sum,map_mul,sum_mul,mul_sum,sub_eq_add_neg,cyclicWave_add]
  rw [sum_comm]
  calc
    _ = ∑ a : ZMod N, ∑ b : ZMod N,
        (conj (c a)*d b*cyclicWave b (-s))*
          (∑ x : ZMod N, conj (cyclicWave a x)*cyclicWave b x) := by
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      ring
    _ = _ := by
      simp_rw [cyclicWave_orthogonal]
      apply sum_congr rfl
      intro a _
      rw [sum_eq_single a]
      · simp; ring
      · intro b _ h
        simp [Ne.symm h]
      · simp

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

def cyclicCoeffs {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (a : ZMod N) :=
  (N:ℂ)⁻¹*(ZMod.dft f a)

theorem cyclicCoeff_inversion {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    cyclicSynthesis (cyclicCoeffs f) = f := by
  funext x
  have H := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply] at H
  unfold cyclicSynthesis cyclicCoeffs cyclicWave
  rw [← H,smul_eq_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul]
  ring

theorem cyclicSynthesis_normSq {N : ℕ} [NeZero N] (c : ZMod N → ℂ) :
    (∑ x : ZMod N, ‖cyclicSynthesis c x‖^2) = (N:ℝ)*∑ a, ‖c a‖^2 := by
  have H := cyclicSynthesis_correlation c c 0
  have hWave (a : ZMod N) : cyclicWave a 0 = 1 := by simp [cyclicWave]
  simp_rw [sub_zero,neg_zero,hWave,mul_one,← Complex.normSq_eq_conj_mul_self,
    ← Complex.sq_norm] at H
  exact_mod_cast H

theorem cyclicCoeffs_normSq {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    (∑ x : ZMod N, ‖f x‖^2) = (N:ℝ)*∑ a, ‖cyclicCoeffs f a‖^2 := by
  rw [← cyclicSynthesis_normSq,cyclicCoeff_inversion]

theorem cyclicSynthesis_add {N : ℕ} [NeZero N] (c d : ZMod N → ℂ) (x : ZMod N) :
    cyclicSynthesis (fun a => c a+d a) x = cyclicSynthesis c x+cyclicSynthesis d x := by
  simp [cyclicSynthesis,add_mul,sum_add_distrib]

/-- Masked Fourier coefficients split the indicator into complementary
    structured and residual terms, without changing either coefficient. -/
theorem cyclic_projection_split {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (Q : Finset (ZMod N)) :
    let c := cyclicCoeffs f
    let s := cyclicSynthesis (fun a => if a ∈ Q then c a else 0)
    let r := cyclicSynthesis (fun a => if a ∈ Q then 0 else c a)
    ∀ x, s x+r x=f x := by
  classical
  intro c s r x
  have h : (fun a => (if a ∈ Q then c a else 0) + (if a ∈ Q then 0 else c a)) = c := by
    funext a
    by_cases ha : a ∈ Q <;> simp [ha]
  rw [← cyclicSynthesis_add,h]
  exact congrFun (cyclicCoeff_inversion f) x

theorem cyclicCoeffs_real_conj {N : ℕ} [NeZero N] (f : ZMod N → ℝ) (a : ZMod N) :
    conj (cyclicCoeffs (fun x => (f x:ℂ)) a) =
      cyclicCoeffs (fun x => (f x:ℂ)) (-a) := by
  unfold cyclicCoeffs
  rw [ZMod.dft_apply,ZMod.dft_apply,map_mul,map_inv₀,Complex.conj_natCast,map_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  simp only [smul_eq_mul,map_mul,Complex.conj_ofReal,mul_neg,neg_neg]
  have h := cyclicWave_conj (-a) x
  simpa only [cyclicWave,neg_mul,neg_neg,mul_comm x a] using congrArg (fun z : ℂ => z*(f x:ℂ)) h

theorem cyclicSynthesis_real {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (even : ∀ a, conj (c a) = c (-a)) (x : ZMod N) :
    conj (cyclicSynthesis c x) = cyclicSynthesis c x := by
  unfold cyclicSynthesis
  simp_rw [map_sum,map_mul,even,cyclicWave_conj]
  exact Equiv.sum_comp (Equiv.neg _) (fun a => c a*cyclicWave a x)

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

def cyclicBohrMultiplier {N : ℕ} [NeZero N] (B : Finset (ZMod N)) (a : ZMod N) : ℂ :=
  (∑ z ∈ B, cyclicWave a (-z))/(B.card:ℂ)

theorem cyclicBohrMultiplier_le_one {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : B.Nonempty) (a : ZMod N) : ‖cyclicBohrMultiplier B a‖ ≤ 1 := by
  have Bp : (0:ℝ) < B.card := by exact_mod_cast card_pos.mpr hB
  unfold cyclicBohrMultiplier
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ Bp).mpr
  calc
    _ ≤ ∑ z ∈ B, ‖cyclicWave a (-z)‖ := norm_sum_le _ _
    _ = _ := by simp [cyclicWave_norm]

theorem cyclicSynthesis_bohrAverage {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (c : ZMod N → ℂ) (x : ZMod N) :
    complexBohrAverage B (cyclicSynthesis c) x =
      cyclicSynthesis (fun a => c a*cyclicBohrMultiplier B a) x := by
  classical
  unfold complexBohrAverage cyclicSynthesis cyclicBohrMultiplier
  simp_rw [sub_eq_add_neg,cyclicWave_add]
  rw [sum_comm]
  simp_rw [div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  simp_rw [← mul_assoc, sum_mul]
  apply sum_congr rfl
  intro z _
  ring

theorem cyclicSynthesis_sub {N : ℕ} [NeZero N] (c d : ZMod N → ℂ) (x : ZMod N) :
    cyclicSynthesis (fun a => c a-d a) x = cyclicSynthesis c x-cyclicSynthesis d x := by
  simp [cyclicSynthesis,sub_mul,sum_sub_distrib]

/-- Diagonal multiplier error implies a counting L² error via Parseval. -/
theorem cyclicBohrAverage_spectral_error {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (c : ZMod N → ℂ) (ε : ℝ)
    (close : ∀ a, c a ≠ 0 → ‖1-cyclicBohrMultiplier B a‖ ≤ ε) :
    (∑ x, ‖cyclicSynthesis c x - complexBohrAverage B (cyclicSynthesis c) x‖^2) ≤
      ε^2*(∑ x, ‖cyclicSynthesis c x‖^2) := by
  classical
  simp_rw [cyclicSynthesis_bohrAverage, ← cyclicSynthesis_sub]
  rw [cyclicSynthesis_normSq,cyclicSynthesis_normSq, ← mul_assoc, mul_comm (ε^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  by_cases ha : c a = 0
  · simp [ha]
  · have eq : c a-c a*cyclicBohrMultiplier B a = c a*(1-cyclicBohrMultiplier B a) := by ring
    rw [eq,norm_mul,mul_pow,mul_comm (ε^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (close a ha) 2)
      (sq_nonneg _)

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate Real

/-- Chord length on the unit circle is at most the length of its
    shorter arc. -/
theorem unit_circle_chord_le_arc (x : UnitAddCircle) :
    ‖(1:ℂ)-(AddCircle.toCircle x : ℂ)‖ ≤ 2*Real.pi*‖x‖ := by
  obtain ⟨z⟩ := x
  change ‖(1:ℂ)-(AddCircle.toCircle (z:UnitAddCircle) : ℂ)‖ ≤
    2*Real.pi*‖(z:UnitAddCircle)‖
  let e : ℝ := z-(round z:ℤ)
  have he : (e:UnitAddCircle) = (z:UnitAddCircle) := by
    unfold e
    rw [AddCircle.coe_sub]
    have hz : ((round z : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨round z,by simp [zsmul_eq_mul]⟩
    rw [hz,sub_zero]
  have mag : ‖(z:UnitAddCircle)‖ = |e| := by rw [AddCircle.norm_eq]; simp [e]
  rw [mag,← he,AddCircle.toCircle_apply_mk]
  simp only [div_one,Circle.coe_exp]
  apply le_of_sq_le_sq
  · rw [Complex.sq_norm,Complex.normSq_apply]
    have re : (Complex.exp (↑(2*Real.pi*e)*Complex.I)).re = Real.cos (2*Real.pi*e) := by
      simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    have im : (Complex.exp (↑(2*Real.pi*e)*Complex.I)).im = Real.sin (2*Real.pi*e) := by
      simp [Complex.exp_im,Complex.mul_re,Complex.mul_im]
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,re,im]
    have eq : 2*Real.pi*e = 2*(Real.pi*e) := by ring
    rw [eq]
    have trig := Real.sin_sq_add_cos_sq (2*(Real.pi*e))
    have ls := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs : |Real.sin (Real.pi*e)| ≤ |Real.pi*e|) 2
    simp only [sq_abs] at ls
    calc
      _ = 2-2*Real.cos (2*(Real.pi*e)) := by nlinarith only [trig]
      _ ≤ _ := by
        rw [Real.cos_two_mul,show (2*Real.pi*|e|)^2 = (2*Real.pi)^2*|e|^2 by ring, sq_abs]
        nlinarith only [Real.cos_sq_add_sin_sq (Real.pi*e),ls]
  · positivity

end PSCC
namespace PSCC
open Finset AddChar
open scoped Real Pointwise

noncomputable section

def cyclicPhase {N : ℕ} [NeZero N] (a : ZMod N) : ZMod N →+ UnitAddCircle where
  toFun x := ZMod.toAddCircle (a*x)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

theorem cyclicWave_chord {N : ℕ} [NeZero N] (a x : ZMod N) :
    ‖1-cyclicWave a x‖ ≤ 2*Real.pi*‖cyclicPhase a x‖ := by
  exact unit_circle_chord_le_arc (cyclicPhase a x)

theorem cyclicPhase_span {N : ℕ} [NeZero N] (Γ T U : Finset (ZMod N)) (x : ZMod N)
    (r : ℝ) (hr : 0 ≤ r) (sT : T ⊆ Γ) (sU : U ⊆ Γ) (hdisj : Disjoint T U)
    (hx : x ∈ phaseBohr Γ cyclicPhase r) :
    ‖cyclicPhase ((∑ i ∈ T, i) - ∑ i ∈ U, i) x‖ ≤ (Γ.card:ℝ)*r := by
  let atX : ZMod N →+ UnitAddCircle :=
    { toFun := fun a => cyclicPhase a x
      map_zero' := by simp [cyclicPhase]
      map_add' := by intro a b; simp [cyclicPhase,add_mul] }
  exact signed_span_phase_norm Γ T U atX r hr sT sU hdisj
    ((mem_phaseBohr Γ cyclicPhase r x).mp hx)

theorem cyclicBohr_span_multiplier {N : ℕ} [NeZero N] (Γ T U : Finset (ZMod N))
    (r : ℝ) (hr : 0 ≤ r) (sT : T ⊆ Γ) (sU : U ⊆ Γ) (hdisj : Disjoint T U) :
    ‖1-cyclicBohrMultiplier (phaseBohr Γ cyclicPhase r)
      ((∑ i ∈ T, i) - ∑ i ∈ U, i)‖ ≤ 2*Real.pi*((Γ.card:ℝ)*r) := by
  let a := (∑ i ∈ T, i) - ∑ i ∈ U, i
  have Bne : (phaseBohr Γ cyclicPhase r).Nonempty :=
    ⟨0, phaseBohr_zero Γ cyclicPhase hr⟩
  apply bohr_multiplier_close _ (ZMod.stdAddChar.compAddMonoidHom
    (AddMonoidHom.mulLeft a)) _ Bne
  intro z hz
  exact (cyclicWave_chord a (-z)).trans (mul_le_mul_of_nonneg_left
    (cyclicPhase_span Γ T U (-z) r hr sT sU hdisj (phaseBohr_neg Γ cyclicPhase hz))
    (by positivity))

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

/-- Convert the shifted Parseval identity into the real residual
    autocorrelation formula used to define exceptional differences. -/
theorem cyclicSynthesis_real_correlation {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (even : ∀ a, conj (c a) = c (-a)) (s : ZMod N) :
    (∑ x, (cyclicSynthesis c x).re * (cyclicSynthesis c (x-s)).re) =
      (N:ℝ)*∑ a, ‖c a‖^2 * (cyclicWave a (-s)).re := by
  have H := cyclicSynthesis_correlation c c s
  have real (x : ZMod N) : ((cyclicSynthesis c x).re : ℂ) = cyclicSynthesis c x := by
    apply Complex.ext
    · simp
    · simp [(Complex.conj_eq_iff_im.mp (cyclicSynthesis_real c even x))]
  have L (x : ZMod N) : conj (cyclicSynthesis c x)*cyclicSynthesis c (x-s) =
      ((cyclicSynthesis c x).re * (cyclicSynthesis c (x-s)).re : ℝ) := by
    rw [cyclicSynthesis_real c even x,Complex.ofReal_mul,real x,real (x-s)]
  simp_rw [L,← Complex.normSq_eq_conj_mul_self,← Complex.sq_norm] at H
  have Hr := congrArg Complex.re H
  have hh : ((N:ℂ)*∑ a, (‖c a‖^2:ℝ)*cyclicWave a (-s)).re =
      (N:ℝ)*∑ a, ‖c a‖^2*(cyclicWave a (-s)).re := by
    rw [show (N:ℂ) = ((N:ℝ):ℂ) by norm_cast, Complex.re_ofReal_mul]
    congr 1
    rw [show (∑ a, ((‖c a‖^2:ℝ):ℂ)*cyclicWave a (-s)).re =
      ∑ a, (((‖c a‖^2:ℝ):ℂ)*cyclicWave a (-s)).re from map_sum Complex.reCLM _ _]
    simp only [Complex.re_ofReal_mul]
  simpa only [← Complex.ofReal_sum,Complex.ofReal_re,hh] using Hr

/-- Conjugate-symmetric coefficients remain so after a symmetric
    frequency mask. -/
theorem cyclicMasked_even {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (Q : Finset (ZMod N)) (sym : ∀ a ∈ Q, -a ∈ Q)
    (even : ∀ a, conj (c a) = c (-a)) (a : ZMod N) :
    conj (if a ∈ Q then c a else 0) = if -a ∈ Q then c (-a) else 0 := by
  classical
  by_cases ha : a ∈ Q
  · simp [ha,sym a ha,even]
  · have hn : -a ∉ Q := fun h => ha (by simpa using sym (-a) h)
    simp [ha,hn]

/-- Masked real residuals have the desired spectral autocorrelation. -/
theorem cyclicMasked_real_correlation {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (Q : Finset (ZMod N)) (sym : ∀ a ∈ Q, -a ∈ Q) (s : ZMod N) :
    let c := cyclicCoeffs (fun x => (f x:ℂ))
    let r := cyclicSynthesis (fun a => if a ∈ Q then c a else 0)
    (∑ x, (r x).re*(r (x-s)).re) =
      (N:ℝ)*∑ a ∈ Q, ‖c a‖^2*(cyclicWave a (-s)).re := by
  classical
  intro c r
  have H := cyclicSynthesis_real_correlation (fun a => if a ∈ Q then c a else 0)
    (cyclicMasked_even c Q sym (cyclicCoeffs_real_conj f)) s
  change _ = _ at H
  rw [H]
  congr 1
  conv_rhs => rw [show Q = (univ : Finset (ZMod N)).filter (· ∈ Q) by ext; simp, sum_filter]
  exact sum_congr rfl fun a _ => by by_cases h : a ∈ Q <;> simp [h]

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

/-- Decomposition of the actual cyclic Fourier spectrum with normalized
    Parseval weights, leaving a real residual with small autocorrelations
    outside the counted exceptional differences. -/
theorem cyclic_spectral_residual {N : ℕ} [NeZero N] (f : ZMod N → ℝ)
    (n κ : ℝ) (hn : 0 < n) (hk : 0 < κ) (m : ℕ)
    (energy : (∑ x,f x^2) = n) :
    let c := cyclicCoeffs (fun x => (f x:ℂ))
    ∃ (Q E : Finset (ZMod N)) (chunks : List (Finset (ZMod N))),
      E.card ≤ 2*m ∧ (∀ a ∈ Q, -a ∈ Q) ∧
      (chunks.length:ℝ) ≤ 2/κ ∧
      (∀ a ∉ Q, ∃ H ∈ chunks, a ∈ H) ∧
      (∀ H ∈ chunks, ∃ U : Finset (ZMod N), m < U.card ∧
        ∀ a ∈ H, κ/2*(U.card:ℝ) ≤ ‖∑ d ∈ U, cyclicWave a d‖) ∧
      ∀ d ∉ E,
        let r := cyclicSynthesis (fun a => if a ∈ Q then c a else 0)
        |∑ x, (r x).re*(r (x-d)).re| ≤ κ*n := by
  classical
  intro c
  let w (a : ZMod N) := (N:ℝ)/n*‖c a‖^2
  let chi (a d : ZMod N) := (cyclicWave a d).re
  have en : (N:ℝ)*(∑ a, ‖c a‖^2) = n := by
    rw [← cyclicCoeffs_normSq (fun x => (f x:ℂ))]
    simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact energy
  have total : ∑ a, w a ≤ 1 := by
    unfold w
    rw [← mul_sum]
    have eq : ((N:ℝ)/n)*(∑ a, ‖c a‖^2) = 1 := by
      rw [div_mul_eq_mul_div,en,div_self hn.ne']
    exact eq.le
  have χeven (a d : ZMod N) : chi (-a) d = chi a d := by
    unfold chi
    rw [← cyclicWave_conj,Complex.conj_re]
  obtain ⟨Q,_,E,_,chunks,Ecard,stable,bound,cert,cover,num⟩ :=
    spectral_decomposition_symmetric (univ : Finset (ZMod N)) univ w chi κ hk m
      (fun a _ => by unfold w; positivity) total
      (fun a => -a) neg_neg (fun a _ => mem_univ _) χeven
      (fun a _ d _ => (Complex.abs_re_le_norm _).trans_eq (cyclicWave_norm a d))
  refine ⟨Q,E,chunks,Ecard,stable,num,?_,?_,?_⟩
  · intro a ha
    exact (cover a (mem_univ _)).resolve_left ha
  · intro H hH
    obtain ⟨U,_,hm,havg⟩ := cert H hH
    refine ⟨U,hm,?_⟩
    intro a ha
    have Up : 0 < (U.card:ℝ) := by exact_mod_cast (show 0 < U.card by omega)
    have h := havg a ha
    rw [abs_div,abs_of_pos Up] at h
    refine ((le_div_iff₀ Up).mp h).trans ?_
    have re : (∑ d ∈ U, cyclicWave a d).re = ∑ d ∈ U, chi a d :=
      map_sum Complex.reCLM _ _
    rw [← re]
    exact Complex.abs_re_le_norm _
  · intro d hd r
    have h := bound d (mem_univ _) hd
    have evenD (a : ZMod N) : (cyclicWave a (-d)).re = chi a d := by
      have hh : cyclicWave a (-d) = cyclicWave (-a) d := by
        unfold cyclicWave
        rw [mul_neg,neg_mul]
      rw [hh]
      exact χeven a d
    have corr := cyclicMasked_real_correlation f Q stable d
    change (∑ x, (r x).re*(r (x-d)).re) =
      (N:ℝ)*∑ a ∈ Q, ‖c a‖^2*(cyclicWave a (-d)).re at corr
    rw [corr]
    simp_rw [evenD]
    have eq : (N:ℝ)*(∑ a ∈ Q, ‖c a‖^2*chi a d) =
        n*(∑ a ∈ Q, w a*chi a d) := by
      unfold w
      simp_rw [mul_assoc]
      rw [← mul_sum]
      field_simp
    rw [eq,abs_mul,abs_of_pos hn,mul_comm κ n]
    exact mul_le_mul_of_nonneg_left h hn.le

end

end PSCC
namespace PSCC
open Finset AddChar
open scoped ComplexConjugate

noncomputable section

/-- Two passes of averaging at most double the diagonal spectral error. -/
theorem cyclicBohrAverage_twice_error {N : ℕ} [NeZero N] (B : Finset (ZMod N))
    (hB : B.Nonempty) (c : ZMod N → ℂ) (ε : ℝ)
    (close : ∀ a, c a ≠ 0 → ‖1-cyclicBohrMultiplier B a‖ ≤ ε) :
    (∑ x, ‖cyclicSynthesis c x -
      complexBohrAverage B (complexBohrAverage B (cyclicSynthesis c)) x‖^2) ≤
      (2*ε)^2*(∑ x, ‖cyclicSynthesis c x‖^2) := by
  classical
  let μ := cyclicBohrMultiplier B
  have f1 : complexBohrAverage B (cyclicSynthesis c) =
      cyclicSynthesis (fun a => c a*μ a) := funext (cyclicSynthesis_bohrAverage B c)
  have f2 (x : ZMod N) : complexBohrAverage B (complexBohrAverage B (cyclicSynthesis c)) x =
      cyclicSynthesis (fun a => c a*μ a*μ a) x := by
    rw [f1]
    exact cyclicSynthesis_bohrAverage B _ _
  simp_rw [f2, ← cyclicSynthesis_sub]
  rw [cyclicSynthesis_normSq,cyclicSynthesis_normSq,
    ← mul_assoc, mul_comm ((2*ε)^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  by_cases ha : c a = 0
  · simp [ha]
  · have eq : c a-c a*μ a*μ a = c a*((1-μ a)*(1+μ a)) := by ring
    have H : ‖1+μ a‖ ≤ 2 := (norm_add_le _ _).trans (by
      have hh := cyclicBohrMultiplier_le_one B hB a
      rw [norm_one]
      linarith only [hh])
    have er : ‖(1-μ a)*(1+μ a)‖ ≤ 2*ε := by
      rw [norm_mul]
      have q := close a ha
      calc
        _ ≤ ε*2 := mul_le_mul q H (norm_nonneg _) ((norm_nonneg _).trans q)
        _ = _ := mul_comm _ _
    rw [eq,norm_mul,mul_pow,mul_comm ((2*ε)^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) er 2) (sq_nonneg _)

/-- Restricting to any subset of coefficients cannot increase counting
    L² energy. This applies to both complementary parts of the indicator. -/
theorem cyclicMasked_energy_le {N : ℕ} [NeZero N] (c : ZMod N → ℂ)
    (Q : Finset (ZMod N)) :
    (∑ x, ‖cyclicSynthesis (fun a => if a ∈ Q then c a else 0) x‖^2) ≤
      ∑ x, ‖cyclicSynthesis c x‖^2 := by
  classical
  rw [cyclicSynthesis_normSq,cyclicSynthesis_normSq]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro a _
  by_cases h : a ∈ Q <;> simp [h,sq_nonneg]

end

end PSCC
