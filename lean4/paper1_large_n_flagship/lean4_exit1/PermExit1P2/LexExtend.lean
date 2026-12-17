module

public import PermExit1P2.LexMass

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

variable {Z : Space K n (s+1)}

def put (i : Fin n) (W : Word n s) (h : i ∉ W.val) : Word n (s+1) :=
  ⟨insert i W.val,by rw [card_insert_of_notMem h,W.property]⟩

def copies (i : Fin n) (a : K) (y : Layer K n s) (z : Layer K n (s+1)) :=
  (∀ V : Word n (s+1), i ∉ V.val → z V=0) ∧
  (∀ W : Word n s, ∀ h : i ∉ W.val, z (put i W h)=a*y W)

theorem copies.project {a : K} {y : Layer K n s} {z : Layer K n (s+1)}
    (h : copies i a y z) (j : Fin n) (hj : j ≠ i) :
    copies i a (wordProject K s j y) (wordProject K (s+1) j z) := by
  constructor
  · intro V g;simp [wordProject,h.1 V g]
  intro W g
  simp [wordProject,h.2 W g,show j ∈ (put i W g).val ↔ j ∈ W.val by simp [put,hj]]

theorem copies.pure {a : K} {y : Layer K n s} {z : Layer K n (s+1)}
    (h : copies i a y z) {j : Fin n} (hj : j ≠ i) (e : wordProject K s j y=0) :
    wordProject K (s+1) j z=0 := by
  funext V
  by_cases h₁ : i ∈ V.val
  · let W : Word n s := ⟨V.val.erase i,by rw [card_erase_of_mem h₁,V.property];omega⟩
    have g : i ∉ W.val := notMem_erase _ _
    have f : V = put i W g := Subtype.ext (insert_erase h₁).symm
    rw [f]
    have d := (h.project j hj).2 W g
    rw [e,Pi.zero_apply,mul_zero] at d
    exact d
  simp [wordProject,h.1 _ h₁]

def liftable (i : Fin n) (Y : Space K n s) (Z : Space K n (s+1)) :=
  ∀ y ∈ Y, ∃ z ∈ Z, ∃ a : K, a ≠ 0 ∧ copies i a y z

theorem liftable.leads (h : liftable i Y Z) (a : lead r Y S) (hi : i ∉ S) :
    lead r Z (insert i S) := by
  induction r generalizing Y Z with
  | nil =>
    obtain ⟨e,y,hy,d⟩ := a
    obtain ⟨z,hz,m,hm,b⟩ := h y hy
    refine ⟨by rw [card_insert_of_notMem hi,e],z,hz,?_⟩
    exact (b.2 ⟨S,e⟩ hi).symm ▸ mul_ne_zero hm d
  | cons j r ih =>
    rw [lead] at a ⊢
    apply ih _ a
    intro w hw
    by_cases g : j=i
    · subst j
      simp only [bit,hi,decide_false,piece,Bool.false_eq_true,ite_false] at hw
      obtain ⟨z,hz,m,hm,b⟩ := h w hw.1
      have f : wordProject K (s+1) i z = z := by
        funext V
        by_cases e : i ∈ V.val
        · simp [wordProject,e]
        simp [wordProject,e,b.1 V e]
      rw [show bit i (insert i S)=true by simp [bit]]
      exact ⟨z,mem_map.mpr ⟨z,hz,f⟩,m,hm,b⟩
    rw [show bit j (insert i S) = bit j S by simp [bit,g]]
    cases e : bit j S <;> rw [e] at hw
    · obtain ⟨z,hz,m,hm,b⟩ := h w hw.1
      exact ⟨z,⟨hz,LinearMap.mem_ker.mpr (b.pure g hw.2)⟩,m,hm,b⟩
    obtain ⟨y,hy,rfl⟩ := mem_map.mp (show w ∈ Y.map (wordProject K s j) from hw)
    obtain ⟨z,hz,m,hm,b⟩ := h y hy
    exact ⟨_,mem_map.mpr ⟨z,hz,rfl⟩,m,hm,b.project j g⟩

