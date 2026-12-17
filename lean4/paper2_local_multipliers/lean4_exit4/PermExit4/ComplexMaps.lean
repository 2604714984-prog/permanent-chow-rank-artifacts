module
public import PermExit4.BlockMoments
public import PermExit4.MaxRank

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}

def cubeEquiv : Words J K ≃ₗ[K] Words J K :=
  LinearEquiv.ofBijective evaluateCube
    ⟨eval_cube_injective,LinearMap.surjective_of_injective eval_cube_injective⟩

theorem cube_coordinate (j : J) (x : Words J K) (T : Finset J) :
    evaluateCube (pick j x) T = if j ∈ T then evaluateCube x T else 0 := by
  induction x using word_induction with
  | word S _ => simp [evaluateCube, insert_subset_iff,ite_and]
  | zero => simp
  | add a b ha hb => by_cases h : j ∈ T <;> simp_all
  | smul r a ha => by_cases h : j ∈ T <;> simp_all

theorem filtered_codomain {A : Type*} [Fintype A] (u : J → A → K) (c : A → K)
    (g : middle A J K d) : filtered u c d g ∈ low J K (d+1) := by
  change dOne _ g.val ∈ _
  rw [dOne_apply]
  exact Submodule.sum_mem _ fun i _ => eq_low u i (g.property i (Set.mem_univ _))

variable {A : Type*} [Fintype A] [LinearOrder A] {c : A → K} {b : A → Finset J}

abbrev WedgePair (A : Type*) [LinearOrder A] := {p : A × A // p.1 < p.2}

def pairMap (f : Ops A J K) (i j : A) : Words J K →ₗ[K] (A → Words J K) :=
  ((LinearMap.single K (fun _ : A => Words J K) i).comp (f j)) -
  ((LinearMap.single K (fun _ : A => Words J K) j).comp (f i))

def dTwo (f : Ops A J K) (d : ℕ) :
    (WedgePair A → low J K (d-1)) →ₗ[K] (A → Words J K) :=
  ∑ p : WedgePair A, ((pairMap f p.val.1 p.val.2).comp
    (low J K (d-1)).subtype).comp (LinearMap.proj p)

omit [Fintype J] [DecidableEq J] in
theorem dTwo_image (f : Ops A J K) :
    LinearMap.range (dTwo f d) = boundaries f d := by
  have single (i j : A) (h : i < j) (x : Words J K) (hx : x ∈ low J K (d-1)) :
      pairRel f i j x ∈ LinearMap.range (dTwo f d) := by
    let p : WedgePair A := ⟨(i,j),h⟩
    refine ⟨Pi.single p (⟨x,hx⟩ : low J K (d-1)),?_⟩
    rw [dTwo,LinearMap.sum_apply,sum_eq_single p]
    · simp only [LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_same]
      rfl
    · intro q _ hn
      simp [hn]
    · simp
  apply le_antisymm
  · rintro _ ⟨g,rfl⟩
    rw [dTwo,LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun p _ => Submodule.subset_span ?_
    exact ⟨p.val.1,p.val.2,(g p).val,(g p).property,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,x,hx,rfl⟩
    rcases lt_trichotomy i j with h|rfl|h
    · exact single i j h x hx
    · simp [pairRel]
    · simpa [pairRel] using (LinearMap.range (dTwo f d)).neg_mem (single j i h x hx)

theorem complex_zero (u : J → A → K) :
    (dOne (equation u c)).comp (dTwo (equation u c) d) = 0 := by
  apply LinearMap.ext
  intro x
  exact dOne_dTwo (d := d) u (dTwo_image (equation u c) ▸
    (LinearMap.mem_range_self (dTwo (equation u c) d) x))

theorem middle_exact [CharZero K] (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hs : ∀ i, 2*d ≤ (b i).card+1) :
    middle A J K d ⊓ LinearMap.ker (dOne (repeatOps b c)) =
      LinearMap.range (dTwo (repeatOps b c) d) := by
  rw [dTwo_image]
  apply le_antisymm
  · intro g hg
    exact (exact_long hp hs g (fun i => hg.1 i (Set.mem_univ i)) 0
      (by rw [zero_smul]; exact hg.2)).2
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,j,x,hx,rfl⟩
    refine ⟨?_,?_⟩
    · intro a _
      have h (i j : A) : (Pi.single i (block (b j) (c j) x) : A → Words J K) a ∈ low J K d := by
        rw [Pi.single_apply]
        split
        · by_cases hd : d = 0
          · have e : x = 0 := funext fun S => hx S (by omega)
            simp [e]
          have hl := block_low (b j) (c j) hx
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hl
        · simp
      exact Submodule.sub_mem _ (h i j) (h j i)
    · rw [SetLike.mem_coe,LinearMap.mem_ker,pairRel,map_sub,dOne_single,dOne_single]
      exact sub_eq_zero.mpr (block_comm _ _ _ _ _)

end PermExit4

