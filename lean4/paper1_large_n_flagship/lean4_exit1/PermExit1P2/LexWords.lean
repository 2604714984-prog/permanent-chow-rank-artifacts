module

public import PermExit1P2.SwapBridge
public import PermExit1P2.CommonPrefix

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

def bit (i : Fin n) (S : Flags n) : Bool := decide (i ∈ S)

def lead : History n → Space K n s → Flags n → Prop
  | [], V, T => ∃ h : T.card=s, ∃ y ∈ V, y ⟨T,h⟩ ≠ 0
  | j::u, V, T => lead u (piece V j (bit j T)) T

open scoped Classical in
def mark (r : History n) (Y : Space K n s) (S : Flags n) : ℝ :=
  if lead r Y S then 1 else 0

theorem binary (r : History n) (Y : Space K n s) (S : Flags n) :
    mark r Y S=0 ∨ mark r Y S=1 := by unfold mark;split <;> simp

theorem rewind (a : lead r Y S) : ∃ h : S.card=s, ∃ y ∈ Y, y ⟨S,h⟩ ≠ 0 := by
  induction r generalizing Y with
  | nil => exact a
  | cons j u ih =>
    rw [lead] at a
    obtain ⟨h,x,hx,e⟩ := ih a
    by_cases hi : j ∈ S
    · simp only [bit,hi,decide_true,piece,ite_true] at hx
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact ⟨h,y,hy,by simpa [wordProject,hi] using e⟩
    simp only [bit,hi,decide_false,piece,Bool.false_eq_true,ite_false] at hx
    exact ⟨h,x,hx.1,e⟩

theorem leadSupport (a : lead r Y S) (h : Supported R P Y) : S ∩ R=P := by
  obtain ⟨g,y,hy,e⟩ := rewind a
  exact h y hy ⟨S,g⟩ e

theorem markZero (a : ¬lead r Y S) : mark r Y S = 0 := ite_eq_right a

theorem markOne (a : lead r Y S) : mark r Y S = 1 := ite_eq_left a

theorem markStep (i : Fin n) (r : History n) (Y : Space K n s) (S : Flags n) :
    mark (i::r) Y S = mark r (piece Y i (bit i S)) S := by
  by_cases a : lead r (piece Y i (bit i S)) S
  · exact (markOne (by rw [lead];exact a)).trans (markOne a).symm
  exact (markZero (by rw [lead];exact a)).trans (markZero a).symm

theorem pieceBit {z : Bool} (a : lead r (piece Y i z) S) : bit i S = z := by
  have h := leadSupport a (supportPiece (R:=∅) (P:=∅)
    (Y:=Y) (by intro _ _ _ _;simp) i z)
  cases z <;> by_cases f : i ∈ S <;> simp [bit,f] <;>
    have g := congrArg (fun A => i ∈ A) h <;> simp [f] at g

theorem markSplit (r : History n) (Y : Space K n s) (S : Flags n) (i : Fin n) :
    mark (i::r) Y S = mark r (piece Y i true) S + mark r (piece Y i false) S := by
  rw [markStep]
  cases h : bit i S
  · rw [markZero (r:=r) (Y:=piece Y i true) (S:=S) (fun e => by
      have := pieceBit e;simp_all),zero_add]
  rw [markZero (r:=r) (Y:=piece Y i false) (S:=S) (fun e => by
    have := pieceBit e;simp_all),add_zero]

theorem leadMono {Z : Space K n s} (h : Y ≤ Z) (a : lead r Y S) : lead r Z S := by
  induction r generalizing Y Z with
  | nil =>
    obtain ⟨t,y,hy,e⟩ := a
    exact ⟨t,y,h hy,e⟩
  | cons i u ih =>
    rw [lead] at a ⊢
    exact ih (by unfold piece;split;exact map_mono h;exact inf_le_inf_right _ h) a

theorem leadImage (i : Fin n) (hi : i ∈ S) (a : lead r Y S) :
    lead r (piece Y i true) S := by
  induction r generalizing Y with
  | nil =>
    obtain ⟨t,y,hy,e⟩ := a
    exact ⟨t,wordProject K s i y,mem_map.mpr ⟨y,hy,rfl⟩,by simpa [wordProject,hi]⟩
  | cons j u ih =>
    rw [lead] at a ⊢
    have g : ∀ y, wordProject K s j (wordProject K s i y) =
        wordProject K s i (wordProject K s j y) := by
      intro y;funext W;by_cases b : i ∈ W.val <;> by_cases d : j ∈ W.val <;>
        simp [wordProject,b,d]
    apply leadMono _ (ih a)
    cases bit j S
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨mem_map.mpr ⟨y,hy.1,rfl⟩,LinearMap.mem_ker.mpr
        (by rw [g,LinearMap.mem_ker.mp hy.2,map_zero])⟩
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact mem_map.mpr ⟨_,mem_map.mpr ⟨y,hy,rfl⟩,g y⟩

