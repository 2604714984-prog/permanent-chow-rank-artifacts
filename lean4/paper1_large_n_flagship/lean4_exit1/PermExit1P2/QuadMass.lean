module

public import PermExit1P2.QuadPattern

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {s : ℕ}

def tau (V : Space K n s) (i : Fin n) :=
  dim (V.map (wordProject K s i))+dim (absentImage V i)-dim V

theorem maskBound (H : Flags n) (V : Space K n s) (f : Layer K n s →ₗ[K] Layer K n s)
    (diag : ∀ (x : Layer K n s) A, x A = 0 → f x A = 0)
    (comm : ∀ x k, f (mask K s H k x) = mask K s H k (f x)) :
    ∑ k ∈ range (timeEnd n), dim ((part H V k).map f) ≤ dim (V.map f) := by
  rw [← mass H (V.map f)]
  refine sum_le_sum fun k _ => dim_mono ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨f x,⟨⟨x,hx.1,rfl⟩,fun A ha => diag x A (hx.2 A ha)⟩,(comm x k).symm⟩

theorem tauSum (H : Flags n) (V : Space K n s) (i : Fin n) :
    ∑ k ∈ range (timeEnd n), tau (part H V k) i ≤ tau V i := by
  unfold tau absentImage
  rw [sum_sub_distrib,sum_add_distrib,mass]
  refine sub_le_sub ?_ le_rfl
  apply add_le_add
  · apply maskBound
    · intro x A h; simp [wordProject,h]
    intro x k;funext A;simp [wordProject,mask];split_ifs <;> simp_all
  · apply maskBound
    · intro x A h; simp [away,wordProject,h]
    intro x k;funext A;simp [away,wordProject,mask];split_ifs <;> simp_all

theorem support (H : Flags n) (V : Space K n s) (k : ℕ) (x : Layer K n s)
    (hx : x ∈ part H V k) (A : Word n s) (ha : x A ≠ 0) :
    grade H A = k := by
  obtain ⟨y,_,rfl⟩ := hx
  by_contra h
  exact ha (ite_eq_right h)

open scoped Classical in
theorem hasMass (H : Flags n) (V : Space K n s) (i : Fin n) (ih : i ∈ H) :
    dim (purePresent V i) ≤ ∑ k ∈ range (timeEnd n),
      if ∃ F ⊆ H, i ∈ F ∧ number F = k then dim (part H V k) else 0 := by
  classical
  rw [← mass H (purePresent V i)]
  apply sum_le_sum
  intro k _
  split
  · apply dim_mono
    exact map_mono (fun x hx => ⟨hx.1.1,hx.2⟩)
  · next h =>
    have g : part H (purePresent V i) k = ⊥ := by
      apply eq_bot_iff.mpr
      rintro _ ⟨x,hx,rfl⟩
      show mask K s H k x = 0
      funext A
      change (if grade H A = k then x A else 0) = 0
      split
      · next ha =>
        have p : i ∉ A.val := fun hi => h ⟨_,inter_subset_right,mem_inter.mpr ⟨hi,ih⟩,ha⟩
        have q := congrFun (LinearMap.mem_ker.mp hx.1.2) A
        simpa [away,wordProject,p] using q
      · rfl
    simp [g,dim]

