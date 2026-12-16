import PSCC
import PSCCPatterns
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Complex.Exponential

namespace PSCC
open Finset

/-- Finite weighted expectation. The support may be the quotient of a
    probability space by the finitely many indicator outcomes. -/
def fExp {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (f : Ω → ℝ) : ℝ :=
  ∑ x ∈ S, w x*f x

theorem fExp_add {Ω : Type*} (S : Finset Ω) (w f g : Ω → ℝ) :
    fExp S w (fun x => f x+g x) = fExp S w f+fExp S w g := by
  simp only [fExp, mul_add, sum_add_distrib]

theorem fExp_sub {Ω : Type*} (S : Finset Ω) (w f g : Ω → ℝ) :
    fExp S w (fun x => f x-g x) = fExp S w f-fExp S w g := by
  simp only [fExp, mul_sub, sum_sub_distrib]

theorem fExp_scale {Ω : Type*} (S : Finset Ω) (w f : Ω → ℝ) (a : ℝ) :
    fExp S w (fun x => a*f x) = a*fExp S w f := by
  unfold fExp
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  ring

theorem fExp_const {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ) (a : ℝ)
    (normed : ∑ x ∈ S, w x = 1) :
    fExp S w (fun _ => a) = a := by
  unfold fExp
  rw [← sum_mul, normed, one_mul]

theorem fExp_sum {Ω ι : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (I : Finset ι) (f : ι → Ω → ℝ) :
    fExp S w (fun x => ∑ i ∈ I, f i x) = ∑ i ∈ I, fExp S w (f i) := by
  unfold fExp
  simp_rw [mul_sum]
  exact sum_comm

/-- The second moment of a count of pairwise independent indicators.
    The usual covariance cancellation requires no mutual independence. -/
theorem placement_count_variance {Ω ι : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (I : Finset ι) (indicator : ι → Ω → ℝ) (p : ℝ)
    (normed : ∑ x ∈ S, w x = 1)
    (marginal : ∀ i ∈ I, fExp S w (indicator i) = p)
    (square : ∀ i ∈ I, fExp S w (fun x => (indicator i x)^2) = p)
    (pair : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      fExp S w (fun x => indicator i x*indicator j x) = p*p) :
    let count := fun x => ∑ i ∈ I, indicator i x
    let mean := (I.card : ℝ)*p
    fExp S w (fun x => count x) = mean ∧
      fExp S w (fun x => (count x-mean)^2) = mean*(1-p) := by
  classical
  intro count mean
  have Emean : fExp S w count = mean := by
    unfold count mean
    rw [fExp_sum]
    calc
      _ = ∑ _i ∈ I, p := sum_congr rfl marginal
      _ = _ := by simp
  have Eprod(i : ι) (hi : i ∈ I) (j : ι) (hj : j ∈ I) :
      fExp S w (fun x => indicator i x*indicator j x) =
        p*p + (if i=j then p-p*p else 0) := by
    by_cases h : i=j
    · subst j
      have hsq := square i hi
      simp only [pow_two] at hsq
      rw [hsq, if_pos rfl]
      ring
    · rw [pair i hi j hj h, if_neg h, add_zero]
  have Esquare : fExp S w (fun x => (count x)^2) =
      mean^2 + (I.card : ℝ)*(p-p*p) := by
    unfold count
    simp_rw [pow_two, sum_mul, mul_sum, fExp_sum]
    have inner (i : ι) (hi : i ∈ I) :
        (∑ j ∈ I, fExp S w (fun x => indicator i x*indicator j x)) =
          (I.card : ℝ)*(p*p)+(p-p*p) := by
      calc
        _ = ∑ j ∈ I, (p*p+(if i=j then p-p*p else 0)) :=
          sum_congr rfl fun j hj => Eprod i hi j hj
        _ = _ := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          simp [eq_comm, hi]
    rw [sum_congr rfl inner, sum_const, nsmul_eq_mul]
    unfold mean
    ring
  refine ⟨Emean, ?_⟩
  have identity : (fun x => (count x-mean)^2) =
      (fun x => (count x)^2 - (2*mean)*count x + mean^2) := by
    funext x
    ring
  rw [identity, fExp_add, fExp_sub, fExp_scale, fExp_const _ _ _ normed, Esquare, Emean]
  unfold mean
  ring

/-- One-sided Chebyshev bound, applied to the fresh coordinate before
    imposing its alignment condition. -/
theorem placement_one_sided {Ω : Type*} (S : Finset Ω) (w f : Ω → ℝ)
    (mu t V : ℝ) (ht : 0 < t) (nonneg : ∀ x ∈ S, 0 ≤ w x)
    (var : fExp S w (fun x => (f x-mu)^2) ≤ V) :
    (∑ x ∈ S.filter (fun x => f x ≤ mu-t), w x) ≤ V/t^2 := by
  classical
  have ht2 : 0 < t^2 := pow_pos ht 2
  apply (le_div_iff₀ ht2).mpr
  rw [sum_mul]
  refine (sum_le_sum ?_).trans ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun x hx _ => mul_nonneg (nonneg x hx) (sq_nonneg _))).trans var)
  intro x hx
  obtain ⟨xs,hx⟩ := mem_filter.mp hx
  have bound : t ≤ mu - f x := by linarith
  have sqbound := pow_le_pow_left₀ ht.le bound 2
  have heq : (mu-f x)^2 = (f x-mu)^2 := by ring
  exact mul_le_mul_of_nonneg_left (heq ▸ sqbound) (nonneg x xs)

end PSCC
namespace PSCC
open Finset

/-- Conditioning on the coordinate alignment event costs its reciprocal
    mass, as opposed to the product of those reciprocals across axes. -/
theorem conditional_failure_bound {Ω : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (eligible fails : Ω → Prop) [DecidablePred eligible] [DecidablePred fails]
    (p B : ℝ) (hp : 0 < p) (hB : 0 ≤ B)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (hcond : p ≤ ∑ x ∈ S.filter eligible, w x)
    (hbad : (∑ x ∈ S.filter fails, w x) ≤ B) :
    (∑ x ∈ S.filter (fun x => eligible x ∧ fails x), w x) /
      (∑ x ∈ S.filter eligible, w x) ≤ B/p := by
  classical
  have sub : S.filter (fun x => eligible x ∧ fails x) ⊆ S.filter fails := by
    intro x hx
    obtain ⟨xs,_,xf⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xs,xf⟩
  have hb : (∑ x ∈ S.filter (fun x => eligible x ∧ fails x), w x) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => hw x (mem_filter.mp hx).1)).trans hbad
  have elig : 0 < ∑ x ∈ S.filter eligible, w x := hp.trans_le hcond
  calc
    _ ≤ B/(∑ x ∈ S.filter eligible, w x) := div_le_div_of_nonneg_right hb elig.le
    _ ≤ B/p := div_le_div_of_nonneg_left hB hp hcond

/-- A fresh coordinate keeps at least a (1−1/(3d)) share of its mean,
    except with mass at most 9d²/μ. The variance estimate is supplied
    by pairwise independence, not by independence of all centres. -/
theorem fresh_coordinate_bound {Ω : Type*} (S : Finset Ω) (w f : Ω → ℝ)
    (mu d : ℝ) (hmu : 0 < mu) (hd : 0 < d) (hw : ∀ x ∈ S, 0 ≤ w x)
    (var : fExp S w (fun x => (f x-mu)^2) ≤ mu) :
    (∑ x ∈ S.filter (fun x => f x ≤ (1-1/(3*d))*mu), w x) ≤ 9*d^2/mu := by
  classical
  have eq1 : (1-1/(3*d))*mu = mu-mu/(3*d) := by ring
  simp_rw [eq1]
  have h := placement_one_sided S w f mu (mu/(3*d)) mu (by positivity) hw var
  have eq2 : mu/(mu/(3*d))^2 = 9*d^2/mu := by field_simp; ring
  exact h.trans_eq eq2

end PSCC
namespace PSCC
open Finset

/-- After all coordinate tests succeed, the losses compound to at most
    one third of the original product prediction. -/
theorem placement_count_after_axes (d : ℕ) (radius count : ℕ → ℝ)
    (hd : 0 < d) (rpos : ∀ i < d, 0 ≤ radius i)
    (c0 : 0 ≤ count 0)
    (success : ∀ i < d,
      (radius i*(1-1/(3*(d:ℝ))))*count i ≤ count (i+1)) :
    (count 0)*(∏ i ∈ range d, radius i)/2 ≤ count d := by
  let f := (1:ℝ)-1/(3*(d:ℝ))
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have small : 1/(3*(d:ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 3*(d:ℝ) by positivity)).mpr
    linarith only [hd1]
  have f0 : 0 ≤ f := sub_nonneg.mpr small
  have iter : ∀ j ≤ d, count 0*(∏ i ∈ range j, radius i)*f^j ≤ count j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj' : j < d := by omega
      calc
        _ = (radius j*f)*(count 0*(∏ i ∈ range j, radius i)*f^j) := by
          rw [prod_range_succ,pow_succ]
          ring
        _ ≤ (radius j*f)*count j := mul_le_mul_of_nonneg_left (ih hj'.le)
          (mul_nonneg (rpos j hj') f0)
        _ ≤ _ := success j hj'
  have bernoulli := one_add_mul_le_pow (a := -(1/(3*(d:ℝ)))) (by linarith only [small]) d
  have hfrac : (d:ℝ)*(1/(3*(d:ℝ))) = 1/3 := by field_simp; ring
  have hf : (1/2:ℝ) ≤ f^d := by
    rw [mul_neg,hfrac] at bernoulli
    have H : (1:ℝ)-1/3 ≤ f^d := by simpa [f, sub_eq_add_neg] using bernoulli
    exact (by norm_num : (1/2:ℝ) ≤ 1-1/3).trans H
  have weight : 0 ≤ count 0*(∏ i ∈ range d, radius i) :=
    mul_nonneg c0 (prod_nonneg fun i hi => rpos i (mem_range.mp hi))
  rw [div_eq_mul_inv]
  simpa only [one_div] using (mul_le_mul_of_nonneg_left hf weight).trans (iter d le_rfl)

end PSCC
namespace PSCC
open Finset

/-- On seeds where the box has at least N·p/2 candidates, the bad-root
    fraction is paid from the expected bad count. On the other seeds
    charge one unit of failure. -/
theorem placement_root_miss {Ω : Type*} (S : Finset Ω) (w count bad miss : Ω → ℝ)
    (N p q : ℝ) (hN : 0 < N) (hp : 0 < p)
    (hw : ∀ x ∈ S, 0 ≤ w x)
    (b0 : ∀ x ∈ S, 0 ≤ bad x)
    (m1 : ∀ x ∈ S, miss x ≤ 1)
    (choose : ∀ x ∈ S, N*p/2 ≤ count x → miss x ≤ bad x/count x)
    (avg : fExp S w bad ≤ N*p*q) :
    fExp S w miss ≤ (∑ x ∈ S.filter (fun x => count x < N*p/2), w x) + 2*q := by
  classical
  let threshold := N*p/2
  have ht : 0 < threshold := by dsimp [threshold]; positivity
  have pt (x : Ω) (hx : x ∈ S) :
      miss x ≤ (if count x < threshold then 1 else 0)+ (1/threshold)*bad x := by
    have nonneg : 0 ≤ (1/threshold)*bad x := mul_nonneg (by positivity) (b0 x hx)
    by_cases h : count x < threshold
    · simpa only [if_pos h] using (m1 x hx).trans (le_add_of_nonneg_right nonneg)
    · have h' := le_of_not_gt h
      rw [if_neg h,zero_add]
      exact (choose x hx h').trans ((div_le_div_of_nonneg_left (b0 x hx) ht h').trans_eq (by ring))
  have applyw : fExp S w miss ≤
      fExp S w (fun x => (if count x < threshold then 1 else 0)+(1/threshold)*bad x) := by
    unfold fExp
    exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (pt x hx) (hw x hx)
  rw [fExp_add, fExp_scale] at applyw
  have countfail : fExp S w (fun x => if count x < threshold then 1 else 0) =
      ∑ x ∈ S.filter (fun x => count x < threshold), w x := by
    unfold fExp
    simp [← sum_filter, mul_ite]
  rw [countfail] at applyw
  refine applyw.trans (add_le_add_left ((mul_le_mul_of_nonneg_left avg (by positivity)).trans_eq ?_) _)
  dsimp [threshold]
  field_simp
  ring

end PSCC
namespace PSCC
open Finset

/-- Expected length of the common second-list candidates. A single uniform
    bias is shared by all candidates; no independence between them is used. -/
theorem placement_expected_list_bound {Ω ι : Type*} (S : Finset Ω) (w : Ω → ℝ)
    (I : Finset ι) (indicator : ι → Ω → ℝ) (r : ℝ)
    (marginal : ∀ i ∈ I, fExp S w (indicator i) ≤ r) :
    fExp S w (fun x => ∑ i ∈ I, indicator i x) ≤ (I.card : ℝ)*r := by
  rw [fExp_sum]
  exact (sum_le_sum marginal).trans_eq (by simp)

theorem geometric_prefix_bound (a : ℝ) (ha : 0 ≤ a) (hlt : a < 1) (D : ℕ) :
    (∑ j ∈ range D, a^j) ≤ 1/(1-a) := by
  have sumEq : (1-a)*(∑ j ∈ range D, a^j) = 1-a^D := by
    induction D with
    | zero => simp
    | succ D ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  apply (le_div_iff₀ (by linarith : 0 < 1-a)).mpr
  rw [mul_comm, sumEq]
  exact sub_le_self _ (pow_nonneg ha _)

/-- The growth of the number of windows per level is offset by the
    exponential decay of failure counts. -/
theorem shared_second_list_budget (D : ℕ) (n M K L : ℝ)
    (n0 : 0 ≤ n) (Mpos : 0 < M) (L0 : 0 ≤ L)
    (length : ℕ → ℝ) (h0 : length 0 ≤ L*n/M*K)
    (hpos : ∀ j < D, length (j+1) ≤
      L*n/M*2*((2:ℝ)*Real.exp (-2))^(j+1)) :
    length 0 + (∑ j ∈ range D, length (j+1)) ≤
      L*n/M*(K+2/(1-2*Real.exp (-2))) := by
  let a := (2:ℝ)*Real.exp (-2)
  have a0 : 0 ≤ a := by unfold a; positivity
  have a1 : a < 1 := by
    have ep : (3:ℝ) ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp (2:ℝ)]
    have en : Real.exp (-2:ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg _
    unfold a
    rw [en, ← div_eq_mul_inv]
    exact (div_lt_iff₀ (Real.exp_pos 2)).mpr (by linarith only [ep])
  have sumB : (∑ j ∈ range D, a^(j+1)) ≤ 1/(1-a) := by
    calc
      _ ≤ ∑ j ∈ range D, a^j := by
        apply sum_le_sum
        intro j _
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg a0 j) a1.le
      _ ≤ _ := geometric_prefix_bound a a0 a1 D
  have aggregate : (∑ j ∈ range D, length (j+1)) ≤ (L*n/M*2)*(1/(1-a)) := by
    calc
      _ ≤ ∑ j ∈ range D, (L*n/M*2)*a^(j+1) :=
        sum_le_sum fun j hj => hpos j (mem_range.mp hj)
      _ = (L*n/M*2)*(∑ j ∈ range D, a^(j+1)) := by rw [mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left sumB (by positivity)
  exact (add_le_add h0 aggregate).trans_eq (by unfold a; ring)

end PSCC
namespace PSCC
open Finset

/-- Under the actual indexed-tuple draw, conditioning on a sufficiently large
    feasible fibre loses at most a factor 4/3 for a fixed target failure. -/
theorem root_pattern_conditioned_failure (C A X D : Family) (s : ℤ)
    (k : ℕ) (n eta m : ℝ)
    (he : 0 < eta)
    (hx : X.Nonempty) (hC : C.Nonempty) (hc : (C.card : ℝ) ≤ n)
    (hm : 0 ≤ m) (pop : eta*n ≤ reps C A s)
    (hd : ∀ c ∈ C, ∀ x ∈ X, c-x ∈ D)
    (budget : (D.card : ℝ)^k*m ≤ (X.card : ℝ)*(C.card : ℝ)^k/4) :
    let G := (univ : Finset (Fin k → ↥D)).filter
      (fun T => m ≤ ((fibre C X D T).card : ℝ))
    (∑ T ∈ G, cost C A X D {s} T) /
      (∑ T ∈ G, ((fibre C X D T).card : ℝ)) ≤
      (4/3:ℝ)*Real.exp (-eta*(k:ℝ)) := by
  classical
  intro G
  let w (T : Fin k → ↥D) := ((fibre C X D T).card : ℝ)
  let H := (univ : Finset (Fin k → ↥D)).filter (fun T => ¬m ≤ w T)
  let total := (X.card : ℝ)*(C.card : ℝ)^k
  let z := Real.exp (-eta*(k:ℝ))
  have total_pos : 0 < total := by
    have Xp : 0 < (X.card : ℝ) := by exact_mod_cast card_pos.mpr hx
    have Cp : 0 < (C.card : ℝ) := by exact_mod_cast card_pos.mpr hC
    unfold total
    positivity
  have mass : (∑ T, w T) = total := by
    unfold w total
    exact_mod_cast fibre_total C X D k hd
  have Hmass : (∑ T ∈ H, w T) ≤ total/4 := by
    calc
      _ ≤ ∑ _T ∈ H, m := sum_le_sum (fun T hT => le_of_lt (lt_of_not_ge (mem_filter.mp hT).2))
      _ = (H.card : ℝ)*m := by simp
      _ ≤ (D.card : ℝ)^k*m := by
        apply mul_le_mul_of_nonneg_right _ hm
        have h := card_filter_le (univ : Finset (Fin k → ↥D)) (fun T => ¬m ≤ w T)
        have h' : H.card ≤ D.card^k := by
          simpa only [H, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using h
        exact_mod_cast h'
      _ ≤ total/4 := budget
  have H_G : (∑ T ∈ G, w T) + ∑ T ∈ H, w T = total := by
    rw [← mass]
    exact sum_filter_add_sum_filter_not univ (fun T => m ≤ w T) w
  have Gmass : 3*total/4 ≤ ∑ T ∈ G, w T := by linarith only [Hmass, H_G]
  have Gpos : 0 < ∑ T ∈ G, w T := (by positivity : 0 < 3*total/4).trans_le Gmass
  have allcost : (∑ T : Fin k → ↥D, cost C A X D {s} T) =
      (X.card : ℝ)*((missing C A s).card : ℝ)^k := by
    unfold cost
    simp only [sum_singleton]
    exact_mod_cast posterior_count C A X D s k hd
  have e0 : 0 ≤ Real.exp (-eta) := (Real.exp_pos _).le
  have eta_le : eta*(C.card : ℝ) ≤ reps C A s :=
    (mul_le_mul_of_nonneg_left hc he.le).trans pop
  have miss_le : ((missing C A s).card : ℝ) ≤ (1-eta)*(C.card : ℝ) := by
    linarith only [eta_le,missing_add_reps C A s]
  have exp_le : 1-eta ≤ Real.exp (-eta) := by
    linarith only [Real.add_one_le_exp (-eta)]
  have pow_le' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (missing C A s).card)
    (miss_le.trans (mul_le_mul_of_nonneg_right exp_le (Nat.cast_nonneg _))) k
  rw [mul_pow, show Real.exp (-eta)^k = z by
    unfold z; rw [← Real.exp_nat_mul]; congr 1; ring] at pow_le'
  have cost_le : (∑ T ∈ G, cost C A X D {s} T) ≤ total*z := by
    calc
      _ ≤ ∑ T : Fin k → ↥D, cost C A X D {s} T := by
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro T _ _
        unfold cost
        exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
      _ = _ := allcost
      _ ≤ (X.card : ℝ)*(z*(C.card : ℝ)^k) :=
        mul_le_mul_of_nonneg_left pow_le' (Nat.cast_nonneg _)
      _ = _ := by unfold total; ring
  change (∑ T ∈ G, cost C A X D {s} T) / (∑ T ∈ G, w T) ≤ (4/3:ℝ)*z
  apply (div_le_iff₀ Gpos).mpr
  exact cost_le.trans (calc
    total*z = ((4/3:ℝ)*z)*(3*total/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left Gmass (by unfold z; positivity))

end PSCC
namespace PSCC
open Finset

/-- On an earlier-successful prefix, the next mean is bounded below by
    half the full candidate-box prediction. -/
theorem placement_next_mean_lower (d j : ℕ) (hj : j < d) (radius count : ℕ → ℝ)
    (rbound : ∀ i < d, 0 ≤ radius i ∧ radius i ≤ 1) (c0 : 0 ≤ count 0)
    (success : ∀ i < j,
      (radius i*(1-1/(3*(d:ℝ))))*count i ≤ count (i+1)) :
    count 0*(∏ i ∈ range d, radius i)/2 ≤ radius j*count j := by
  let f := (1:ℝ)-1/(3*(d:ℝ))
  have hd : 0 < d := (Nat.zero_le j).trans_lt hj
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have small : 1/(3*(d:ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 3*(d:ℝ) by positivity)).mpr
    linarith only [hd1]
  have f0 : 0 ≤ f := sub_nonneg.mpr small
  have iter : ∀ k ≤ j, count 0*(∏ i ∈ range k, radius i)*f^k ≤ count k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k < j := by omega
      calc
        _ = (radius k*f)*(count 0*(∏ i ∈ range k, radius i)*f^k) := by
          rw [prod_range_succ,pow_succ]
          ring
        _ ≤ (radius k*f)*count k := mul_le_mul_of_nonneg_left (ih hk'.le)
          (mul_nonneg (rbound k (hk'.trans hj)).1 f0)
        _ ≤ _ := success k hk'
  have bernoulli := one_add_mul_le_pow (a := -(1/(3*(d:ℝ)))) (by linarith only [small]) j
  have frac : (j:ℝ)*(1/(3*(d:ℝ))) ≤ 1/3 := by
    have jle : (j:ℝ) ≤ d := by exact_mod_cast hj.le
    have hh := mul_le_mul_of_nonneg_right jle (show 0 ≤ 1/(3*(d:ℝ)) by positivity)
    have he : (d:ℝ)*(1/(3*(d:ℝ))) = 1/3 := by field_simp; ring
    exact hh.trans_eq he
  have fhalf : (1/2:ℝ) ≤ f^j := by
    have hb : 1-(j:ℝ)*(1/(3*(d:ℝ))) ≤ f^j := by simpa [f,sub_eq_add_neg] using bernoulli
    linarith only [hb,frac]
  have prodnon (k : ℕ) (hk : k ≤ d) : 0 ≤ ∏ i ∈ range k, radius i :=
    prod_nonneg fun i hi => (rbound i ((mem_range.mp hi).trans_le hk)).1
  have subset : range (j+1) ⊆ range d := range_mono hj
  have prodle : (∏ i ∈ range d, radius i) ≤ ∏ i ∈ range (j+1), radius i := by
    have tail : (∏ i ∈ range d \ range (j+1), radius i) ≤ 1 := by
      exact prod_le_one
        (fun i hi => (rbound i (mem_range.mp (mem_sdiff.mp hi).1)).1)
        (fun i hi => (rbound i (mem_range.mp (mem_sdiff.mp hi).1)).2)
    calc
      _ = (∏ i ∈ range d \ range (j+1), radius i)*(∏ i ∈ range (j+1), radius i) :=
        (prod_sdiff subset).symm
      _ ≤ _ := mul_le_of_le_one_left (prodnon (j+1) hj) tail
  calc
    _ ≤ count 0*(∏ i ∈ range (j+1), radius i)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left prodle c0) (by norm_num)
    _ = radius j*(count 0*(∏ i ∈ range j, radius i)*(1/2)) := by
      rw [prod_range_succ]
      ring
    _ ≤ radius j*(count 0*(∏ i ∈ range j, radius i)*f^j) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fhalf (mul_nonneg c0 (prodnon j hj.le)))
        (rbound j hj).1
    _ ≤ _ := mul_le_mul_of_nonneg_left (iter j le_rfl) (rbound j hj).1

end PSCC
