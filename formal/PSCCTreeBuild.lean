import PSCCPatterns
import PSCCMerge

namespace PSCC
open Finset
open scoped Pointwise
attribute [local instance] Classical.propDecidable

/-- The non-root construction in §2: choose the concrete patterns, prune,
    and perform the same merger at every branch of a level. The input
    lower bounds and forbidden-offset budgets are purely numerical. -/
theorem paper_tree_construct (A C Q W S : Family) (n K η : ℝ) (D : ℕ)
    (k : ℕ → ℕ) (lower prune : ℕ → ℝ) (R : ℤ)
    (n0 : 0 < n) (K1 : 1 ≤ K) (η0 : 0 < η) (R0 : 0 ≤ R)
    (aSize : (A.card:ℝ) ≤ n) (cSize : (C.card:ℝ) ≤ n)
    (qNe : Q.Nonempty) (wNe : W.Nonempty) (sNe : S.Nonempty)
    (diffSize : ((diff C Q).card:ℝ) ≤ K*n)
    (pop : ∀ s ∈ S, η*n ≤ reps C A s)
    (sumSize : ((Q+W).card:ℝ) ≤ 2*Q.card)
    (initial : lower 0 ≤ Q.card)
    (lowP : ∀ j ≤ D, 0 < lower j)
    (pruneP : ∀ j < D, 0 < prune j)
    (pruneB : ∀ j < D, prune j ≤ lower j*(η/K)^(k j)/8)
    (stepB : ∀ j < D, lower (j+1) ≤ (prune j)^2/(4*Q.card))
    (forbid : ∀ j < D, ∀ U : Family, prune j ≤ (U.card:ℝ) →
      (W.card:ℝ)*((2*R.toNat+1:ℕ):ℝ)^(j+1)*(U.card:ℝ) ≤
        ((U.card:ℝ)^2*(W.card:ℝ)^2/(2*Q.card))/2) :
    let lam := η/(16*K)*η/4
    ∃ (X X' T : ℕ → Family) (u : ℕ → ℤ),
      X 0 = Q ∧
      (∀ j ≤ D, X j ⊆ Q ∧ lower j ≤ (X j).card) ∧
      (∀ j < D, X' j ⊆ X j ∧ (T j).card ≤ k j ∧
        X' j + T j ⊆ C ∧ X (j+1) = merged (X' j) (u j) ∧
        prune j ≤ (X' j).card ∧
        (((diff S (X' j)).filter (fails A (T j))).card:ℝ) ≤
          4*n*Real.exp (-lam*(k j:ℝ))/lam^2) ∧
      shortIndependent R (fun i : Fin D => u i.val) := by
  classical
  intro lam
  have K0 : 0 < K := by linarith
  have ηK : 0 ≤ η/K := (div_pos η0 K0).le
  have Qp : 0 < (Q.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr qNe)
  induction D with
  | zero =>
    refine ⟨fun _ => Q,fun _ => ∅,fun _ => ∅,fun _ => 0,rfl,
      (fun j hj => ?_), (fun j hj => False.elim (Nat.not_lt_zero _ hj)), ?_⟩
    · have h : j=0 := by omega
      exact ⟨Subset.rfl,h.symm ▸ initial⟩
    · intro a _ _ i; exact Fin.elim0 i
  | succ D ih =>
    obtain ⟨X,X',T,u,x₀,xsub,prev,ind⟩ := ih
      (fun j hj => lowP j (Nat.le_succ_of_le hj)) (fun j hj => pruneP j (Nat.lt_succ_of_lt hj))
      (fun j hj => pruneB j (Nat.lt_succ_of_lt hj)) (fun j hj => stepB j (Nat.lt_succ_of_lt hj))
      (fun j hj => forbid j (Nat.lt_succ_of_lt hj))
    have low := xsub D le_rfl
    have ne : (X D).Nonempty := card_pos.mp (Nat.cast_pos.mp ((lowP D (Nat.le_succ _)).trans_le low.2))
    obtain ⟨t,P,pSub,pC,pSize,pFail⟩ := paper_pattern_lemma C A (X D) (diff C Q) S (k D) n K η
      n0 K1 η0 aSize cSize ne sNe
      (fun c hc x hx => mem_biUnion.mpr ⟨c,hc,mem_image.mpr ⟨x,low.1 hx,rfl⟩⟩) diffSize pop
    let V : Family := univ.image (fun i => (t i).val)
    have Vsize : V.card ≤ k D := (card_image_le).trans_eq (by simp)
    have valid : P+V ⊆ C := by
      intro c hc
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hc
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact pC x hx i
    have Pp : prune D ≤ (P.card:ℝ) := (pruneB D (Nat.lt_succ_self _)).trans
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right low.2 (pow_nonneg ηK _))
        (by norm_num)).trans pSize)
    have pne : P.Nonempty := card_pos.mp (Nat.cast_pos.mp ((pruneP D (Nat.lt_succ_self _)).trans_le Pp))
    have support : ((P+W).card:ℝ) ≤ 2*Q.card :=
      (Nat.cast_le.mpr (card_le_card (add_subset_add (pSub.trans low.1) Subset.rfl))).trans sumSize
    obtain ⟨v,vSize,vInd⟩ := merge_independent_step P W u D R R0 ind Q.card pne wNe Qp support
      (forbid D (Nat.lt_succ_self _) P Pp)
    let Y := Function.update X (D+1) (merged P v)
    let Y' := Function.update X' D P
    let T' := Function.update T D V
    let u' := Function.update u D v
    refine ⟨Y,Y',T',u',?_,?_,?_,?_⟩
    · simp [Y,x₀]
    · intro j hj
      rcases lt_or_eq_of_le hj with hj | rfl
      · simpa [Y,ne_of_lt hj] using xsub j (by omega)
      · have msub : merged P v ⊆ Q := (filter_subset _ _).trans (pSub.trans low.1)
        have hsq := pow_le_pow_left₀ (pruneP D (Nat.lt_succ_self _)).le Pp 2
        have msize := (stepB D (Nat.lt_succ_self _)).trans
          ((div_le_div_of_nonneg_right hsq (by positivity)).trans vSize)
        exact ⟨by simpa [Y],by simpa [Y] using msize⟩
    · intro j hj
      rcases lt_or_eq_of_le (show j≤D by omega) with hb | rfl
      · have hjs : j+1 ≠ D+1 := by omega
        have hjs' : j ≠ D+1 := by omega
        simpa [Y,Y',T',u',ne_of_lt hb,hjs,hjs'] using prev j hb
      · refine ⟨by simpa [Y,Y'] using pSub,by simpa [T'] using Vsize,
          by simpa [Y',T'] using valid,by simp [Y,Y',u'],by simpa [Y'] using Pp,?_⟩
        have eq : (diff S P).filter (fails A V) =
            (diff S P).filter (fun y => ∀ i, y-(t i).val ∉ A) := by
          ext y
          simp only [mem_filter]
          refine and_congr_right (fun _ => ?_)
          constructor
          · intro h i
            exact h _ (mem_image_of_mem _ (mem_univ i))
          · intro h p hp
            obtain ⟨i,_,rfl⟩ := mem_image.mp hp
            exact h i
        simpa [Y',T',eq,lam] using pFail
    · have eq : (fun i : Fin (D+1) => u' i.val) =
          Fin.lastCases v (fun i : Fin D => u i.val) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [u']
        · have hn : j.val ≠ D := ne_of_lt j.isLt
          simp [u',hn]
      rwa [eq]

end PSCC
