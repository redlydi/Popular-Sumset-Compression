import PSCCWindowSequence
import PSCCRepair
import PSCCActualCount
import PSCCSecondList
import PSCCRootSeed
import PSCCFirstCost

namespace PSCC
open Finset
open scoped Pointwise

noncomputable def blockCandidates {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (H a : ℕ)
    (X : Family) (r : Fin d → ℝ) (α β : Fin d → UnitAddCircle) (b : TorusBlocks i₀ m a) :
    ↥X.powerset := by
  classical
  refine ⟨torusCandidateFamily X (torusBlockOrigin i₀ m H a b) r α β, mem_powerset.mpr ?_⟩
  exact filter_subset _ _

noncomputable def chosenBlockRoot {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (H a : ℕ)
    (X : Family) (r : Fin d → ℝ) (α β : Fin d → UnitAddCircle) (seed : RootSeed X)
    (b : TorusBlocks i₀ m a) : Option ℤ :=
  rootChoice X seed (blockCandidates i₀ m H a X r α β b)

theorem chosenBlockRoot_mem {X : Family} (seed : RootSeed X) (U : ↥X.powerset)
    (x : ℤ) (hx : rootChoice X seed U = some x) : x ∈ U.val := by
  unfold rootChoice at hx
  cases h : seed U with
  | none => simp [h] at hx
  | some a =>
    have e : (a:ℤ)=x := by simpa [h] using hx
    exact e ▸ a.property

/-- Both lists of the actual one-run output, built without looking at
    which targets will eventually need a repair. -/
noncomputable def paperPlacementList {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (D a : ℕ)
    (A S Q X : Family) (E T : ℕ → Family) (u : ℕ → ℤ) (r : Fin d → ℝ)
    (α β ζ : Fin d → UnitAddCircle) (seed : RootSeed X) : Family :=
  (univ : Finset (TorusBlocks i₀ m a)).biUnion
      (fun b => blockFirstList u T (chosenBlockRoot i₀ m (2^D) a X r α β seed b) D) ∪
    sharedPartnerList (torusFreqHom α) ζ A (paperPartnerCandidates S Q E u) T
      (paperPartnerWindows (torusBaseBox d (fun i => 1/(m i:ℝ)) r) (fun j => torusFreqHom α (u j))) D

/-- If the root in the target block exists and passes its last pattern,
    this actual execution produces an integer representation of s. -/
theorem paperPlacementList_cover {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (D a : ℕ)
    (hm : ∀ i, 0 < m i) (hfirst : m i₀ = 2^D*a)
    (A S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (r q : Fin d → ℝ) (q0 : ∀ i, 0 ≤ q i) (hq : ∀ i, (D:ℝ)*q i ≤ r i)
    (α β ζ : Fin d → UnitAddCircle) (seed : RootSeed (X D))
    (align : ∀ i, ∀ j < D, ‖(u j) • α i-((firstPhase i₀ m i j:ℝ):UnitAddCircle)‖ ≤ q i)
    (initial : X 0 ⊆ Q)
    (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (bad : ∀ s ∈ S, ∀ j < D, ∀ y ∈ X' j, fails A (T j) (s-y) → s-y ∈ E j)
    (s x : ℤ) (hs : s ∈ S)
    (chooseGood :
      let z := torusFreqHom α s+β+ζ
      let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst z
      chosenBlockRoot i₀ m (2^D) a (X D) r α β seed b = some x)
    (topGood : ¬ fails A (T D) (s-x)) :
    CoversSum (paperPlacementList i₀ m D a A S Q (X D) E T u r α β ζ seed) s := by
  classical
  let ψ := torusFreqHom α
  let z := ψ s+β+ζ
  let b := torusBlockIndex i₀ m (2^D) a (by positivity) hm hfirst z
  let root := chosenBlockRoot i₀ m (2^D) a (X D) r α β seed
  let B₀ := (univ : Finset (TorusBlocks i₀ m a)).biUnion
    (fun b => blockFirstList u T (root b) D)
  let Y := paperPartnerCandidates S Q E u
  let W := paperPartnerWindows (torusBaseBox d (fun i => 1/(m i:ℝ)) r) (fun j => ψ (u j))
  have xU := chosenBlockRoot_mem seed (blockCandidates i₀ m (2^D) a (X D) r α β b) x chooseGood
  have xX : x ∈ X D := (mem_filter.mp xU).1
  have xbox : ψ x+β ∈ torusCandidateBox (torusBlockOrigin i₀ m (2^D) a b) r :=
    (mem_filter.mp xU).2
  obtain ⟨bits,base⟩ := actual_leaf_in_partner_window i₀ m D a hm hfirst u α β ζ r q q0 hq
    align x s xbox
  let path (_ : ℤ) (j : ℕ) := treeCentre u bits x D j
  have a0 : s-path s 0 ∈ Y 0 := by
    have H := initial (treeCentre_mem X X' u bits x D xX sub link 0 (Nat.zero_le _))
    exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨path s 0,H,rfl⟩⟩
  have top : ¬ fails A (T D) (s-path s D) := by simpa [path,treeCentre_root] using topGood
  obtain ⟨_,_,cover⟩ := concrete_shared_window_cover ψ ζ A B₀ {s} Y E T u W D path
    (fun y _ j hj t ht => firstList_path_mem univ root u T D j bits (mem_univ b) chooseGood hj ht)
    (fun y hy => by rw [mem_singleton.mp hy]; exact a0)
    (fun y hy => by rw [mem_singleton.mp hy]; exact base)
    (fun j _ => by exact fun _ h => h)
    (fun y _ j hj => treeCentre_step u bits x D j hj)
    (fun y hy j hj hf => by
      have hyEq := mem_singleton.mp hy
      subst y
      exact bad s hs j hj _ (treeCentre_mem_pruned X X' u bits x D j hj xX sub link) hf)
    (fun j _ => by exact fun _ h => h)
    (fun y hy => by rw [mem_singleton.mp hy]; exact top)
  obtain ⟨a,ha,c,hc,h⟩ := cover s (mem_singleton_self _)
  exact ⟨a,mem_union_left _ ha,c,mem_union_right _ hc,h⟩

end PSCC

namespace PSCC
open Finset
open scoped Pointwise

theorem paperPlacementList_subset {d : ℕ} (i₀ : Fin d) (m : Fin d → ℕ) (D a : ℕ)
    (A C S Q : Family) (X X' E T : ℕ → Family) (u : ℕ → ℤ)
    (r : Fin d → ℝ) (α β ζ : Fin d → UnitAddCircle) (seed : RootSeed (X D))
    (hCA : C ⊆ A) (sub : ∀ j < D, X' j ⊆ X j)
    (link : ∀ j < D, X (j+1) ⊆ merged (X' j) (u j))
    (arrive : ∀ j < D, X' j+T j ⊆ C)
    (top : X D+T D ⊆ C) :
    paperPlacementList i₀ m D a A S Q (X D) E T u r α β ζ seed ⊆ A := by
  classical
  intro y hy
  rcases mem_union.mp hy with h | h
  · obtain ⟨b,_,h⟩ := mem_biUnion.mp h
    refine hCA (blockFirstList_subset u T X X' _ D C ?_ sub link arrive top h)
    intro x hx
    exact (mem_filter.mp (chosenBlockRoot_mem seed _ x hx)).1
  · obtain ⟨j,_,h⟩ := mem_biUnion.mp h
    exact (pickPartners_spec A _ (T j)).1 h

end PSCC
