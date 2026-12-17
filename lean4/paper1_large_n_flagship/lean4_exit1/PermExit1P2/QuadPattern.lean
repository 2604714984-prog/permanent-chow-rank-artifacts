module

public import PermExit1P2.QuadFit

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable {s : ℕ}

def number (F : Flags n) :=
  F.card*Fintype.card (Flags n)+(Fintype.equivFin (Flags n) F).val

theorem before {F G : Flags n} (h : F.card < G.card) : number F < number G := by
  unfold number
  have u := Nat.mul_le_mul_right (Fintype.card (Flags n)) (show F.card+1 ≤ G.card from h)
  rw [add_mul,one_mul] at u
  omega

theorem numberInj {F G : Flags n} (h : number F = number G) : F = G := by
  rcases lt_trichotomy F.card G.card with a|a|a
  · exact ((before a).ne h).elim
  · unfold number at h
    rw [a] at h
    exact (Fintype.equivFin _).injective (Fin.ext (Nat.add_left_cancel h))
  exact ((before a).ne h.symm).elim

def timeEnd (n : ℕ) := (n+1)*Fintype.card (Flags n)

theorem below (F : Flags n) : number F < timeEnd n := by
  have hn : F.card ≤ n := by simpa using card_le_univ F
  have h := Nat.mul_le_mul_right (Fintype.card (Flags n)) hn
  unfold number timeEnd
  rw [add_mul,one_mul]
  omega

def grade (H : Flags n) (A : Word n s) := number (A.val ∩ H)

def stage (H : Flags n) (V : Space K n s) (k : ℕ) : Space K n s where
  carrier := {x | x ∈ V ∧ ∀ A, grade H A < k → x A = 0}
  zero_mem' := ⟨V.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨V.add_mem hx.1 hy.1,fun A ha => by
    rw [Pi.add_apply,hx.2 A ha,hy.2 A ha,add_zero]⟩
  smul_mem' := fun c _ hx => ⟨V.smul_mem c hx.1,fun A ha => by
    rw [Pi.smul_apply,hx.2 A ha,smul_zero]⟩

def mask (K : Type u) [Field K] (s : ℕ) (H : Flags n) (k : ℕ) :
    Layer K n s →ₗ[K] Layer K n s where
  toFun x A := if grade H A = k then x A else 0
  map_add' x y := by funext A;split <;> simp_all
  map_smul' c x := by funext A;split <;> simp_all

def part (H : Flags n) (V : Space K n s) (k : ℕ) := (stage H V k).map (mask K s H k)

theorem splitStage (H : Flags n) (V : Space K n s) (k : ℕ) :
    dim (part H V k) + dim (stage H V (k+1)) = dim (stage H V k) := by
  have h : stage H V (k+1) = stage H V k ⊓ LinearMap.ker (mask K s H k) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨hx.1,fun A ha => hx.2 A (by omega)⟩,LinearMap.mem_ker.mpr ?_⟩
      funext A
      change (if grade H A = k then x A else 0) = 0
      split
      · exact hx.2 A (by omega)
      · rfl
    · intro hx
      refine ⟨hx.1.1,fun A ha => ?_⟩
      by_cases a : grade H A = k
      · have h := congrFun (LinearMap.mem_ker.mp hx.2) A
        simpa [mask,a] using h
      exact hx.1.2 A (by omega)
  rw [h]
  exact rankOfMap _ _

theorem mass (H : Flags n) (V : Space K n s) :
    ∑ k ∈ range (timeEnd n), dim (part H V k) = dim V := by
  have a : stage H V 0 = V := by
    exact le_antisymm (fun _ h => h.1) (fun _ h => ⟨h,by simp⟩)
  have b : stage H V (timeEnd n) = ⊥ := by
    exact eq_bot_iff.mpr (fun x hx => show x = 0 from funext fun A => hx.2 A (below _))
  have f (t : ℕ) : ∑ k ∈ range t, dim (part H V k) = dim V-dim (stage H V t) := by
    induction t with
    | zero => simp [a]
    | succ t ih => rw [sum_range_succ,ih]; linarith [splitStage H V t]
  rw [f,b];simp [dim]

