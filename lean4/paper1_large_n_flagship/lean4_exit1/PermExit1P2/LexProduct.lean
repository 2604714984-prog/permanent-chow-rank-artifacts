module

public import PermExit1P2.LexColumns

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

variable {X : Space K n 1} {Z : Space K n (s+1)}

def strip (W : Word n (s+1)) (i : Fin n) (hi : i ∈ W.val) : Word n s :=
  ⟨W.val.erase i,by rw [card_erase_of_mem hi,W.property];omega⟩

def product (x : Layer K n 1) (y : Layer K n s) : Layer K n (s+1) :=
  fun T => ∑ i ∈ T.val, if h : i ∈ T.val then site x i*y (strip T i h) else 0

def acts (X : Space K n 1) (R : Flags n) (Y : Space K n s) (Z : Space K n (s+1)) :=
  ∀ x ∈ X, Avoids x R → ∀ y ∈ Y, product x y ∈ Z

theorem commute (i : Fin n) (x : Layer K n 1) (h : site x i=0) (y : Layer K n s) :
    wordProject K (s+1) i (product x y) = product x (wordProject K s i y) := by
  funext T
  change (if i ∈ T.val then _ else _) = _
  unfold product
  conv_lhs => arg 3;rw [show (0:K) = ∑ _ ∈ T.val, (0:K) by simp]
  rw [← sum_ite_irrel]
  refine sum_congr rfl fun j hj => ?_
  simp only [dite_eq_left hj]
  by_cases u : j=i
  · subst j;simp [h]
  by_cases a : i ∈ T.val <;> simp [wordProject,strip,a,Ne.symm u]

theorem acts.next (a : acts X R Y Z) (i : Fin n) (z : Bool) :
    acts X (insert i R) (piece Y i z) (piece Z i z) := by
  intro x hx h y hy
  have b := h i (mem_insert_self _ _)
  have g := a x hx (fun j hj => h j (mem_insert_of_mem hj))
  cases z
  · refine ⟨g y hy.1,LinearMap.mem_ker.mpr ?_⟩
    rw [commute i x b,LinearMap.mem_ker.mp hy.2]
    funext T;simp [product]
  obtain ⟨v,hv,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
  exact mem_map.mpr ⟨_,g v hv,commute i x b v⟩

theorem acts.extendsWord (a : acts X R Y Z) (g : matchesRank L X)
    (h : L i ∉ slotSpan L R) : liftable i (piece Y i false) (piece Z i true) := by
  obtain ⟨x,hx,ha,hn⟩ := g.direction h
  intro y hy
  have e : wordProject K s i y=0 := hy.2
  refine ⟨wordProject K (s+1) i (product x y),mem_map.mpr ⟨_,a x hx ha y hy.1,rfl⟩,
    site x i,hn,fun V hv => by simp [wordProject,hv],fun W hw => ?_⟩
  have hi : i ∈ (put i W hw).val := mem_insert_self _ _
  change (if i ∈ (put i W hw).val then product x y (put i W hw) else 0) = _
  rw [ite_eq_left hi,product,sum_eq_single_of_mem i hi,dite_eq_left hi,
    show strip (put i W hw) i hi = W from Subtype.ext (erase_insert hw)]
  intro j hj u
  rw [dite_eq_left hj]
  have f := congrFun e (strip (put i W hw) j hj)
  have t : i ∈ (strip (put i W hw) j hj).val := mem_erase.mpr ⟨u.symm,hi⟩
  have z : y (strip (put i W hw) j hj) = 0 := by simpa [wordProject,t] using f
  rw [z,mul_zero]

