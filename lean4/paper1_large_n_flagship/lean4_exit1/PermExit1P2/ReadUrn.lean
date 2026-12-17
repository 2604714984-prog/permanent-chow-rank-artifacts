module

public import PermExit1P2.OpenRead
public import PermExit1P2.Tails

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

def bad (n s k : ℕ) (x : ℝ) (i : ℕ) := if x ≤ |(i:ℝ)-k*s/(n:ℝ)| then (1:ℝ) else 0

def rest (k : ℕ) (x : ℝ) (v : Cursor K n s) : ℝ :=
  if v.R.card ≤ k then
    urn (k-v.R.card) v.occupation (v.m-v.occupation)
      (fun i => bad n s k x (i+v.hits.card)) else 0

theorem restNonneg (k : ℕ) (x : ℝ) (v : Cursor K n s) : 0 ≤ rest k x v := by
  unfold rest
  split
  · apply urnPositive
    intro i
    unfold bad
    split <;> norm_num
  exact le_rfl

theorem draw (k : ℕ) (x : ℝ) (v : Cursor K n s) (lo : 0 < v.occupation)
    (hi : v.occupation < v.m) (h : v.R.card < k)
    (i : Fin n) (hf : i ∈ v.free) (L : Parent K n) (cfg : TreeConfig n) :
    mixMean (v.occupation/(v.m:ℝ)) (rest k x (v.read i hf true L cfg))
      (rest k x (v.read i hf false L cfg)) = rest k x v := by
  have g : i ∉ v.R := fun a => mem_compl.mp hf (mem_union_left _ a)
  have t : i ∉ v.hits := fun a => g (v.subset a)
  have a : (v.read i hf true L cfg).occupation=v.occupation-1 := by
    simp [Cursor.occupation,Cursor.read,card_insert_of_notMem t,Nat.sub_sub]
  have b (z) : (v.read i hf z L cfg).m=v.m-1 := by
    simp [Cursor.m,Cursor.read,card_insert_of_notMem g,Nat.sub_sub]
  have c : (v.read i hf false L cfg).occupation=v.occupation := rfl
  have d (z) : (v.read i hf z L cfg).R.card=v.R.card+1 := card_insert_of_notMem g
  have l : (v.read i hf true L cfg).hits.card=v.hits.card+1 := card_insert_of_notMem t
  have r : (v.read i hf false L cfg).hits=v.hits := rfl
  unfold rest
  simp only [d,a,b,c,l,r,ite_eq_left (show v.R.card+1 ≤ k from h),ite_eq_left h.le]
  conv_rhs =>
    rw [show k-v.R.card=k-(v.R.card+1)+1 by omega,
        show v.m-v.occupation=v.m-1-v.occupation+1 by omega]
    arg 2
    rw [show v.occupation=v.occupation-1+1 by omega]
  rw [urn]
  have u : ((↑(v.occupation-1:ℕ):ℝ)+1)/((↑(v.occupation-1:ℕ):ℝ)+↑(v.m-1-v.occupation:ℕ)+2) =
      (v.occupation:ℝ)/v.m := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel lo]
    congr 1
    exact_mod_cast (show v.occupation-1+(v.m-1-v.occupation)+2=v.m by omega)
  simp only [u,show v.m-1-(v.occupation-1)=v.m-1-v.occupation+1 by omega,
    Nat.sub_add_cancel lo,show ∀ j : ℕ, j+1+v.hits.card=j+(v.hits.card+1) from fun j => by omega]
  rfl
