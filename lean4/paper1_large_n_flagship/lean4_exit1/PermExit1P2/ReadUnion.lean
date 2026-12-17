module

public import PermExit1P2.ReadDrop
public import PermExit1P2.SelectedLeaves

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

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {a : QuadScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B a.sel.tree.config}

def stopped (v : Cursor K n s) := bad n s v.R.card (power n 2 3) v.hits.card

theorem pathUnion (tree : ReadTree A B a.sel.tree.config) (laws : P2SliceInterface A)
    (η : Flags n) (ht : t ≤ a.T) :
    fixedMean univ (fun W => stopped ((tree.flow η).follow W t)) A.s ≤
      ∑ k ∈ range a.T, deviation n A.s (k+1) (power n 2 3) := by
  let w := tree.flow η
  let x := power n 2 3
  have hx : 0 < x := by
    have hn : 0 < n := by omega
    unfold x power;positivity
  have g := tree.validFlow laws η (b:=3) (by omega) (by omega)
  refine le_trans (b:=fixedMean univ (fun W => ∑ k ∈ range a.T, rest (k+1) x
    (w.follow W t)) A.s) (fixedOrder _ _ ?_) ?_
  · intro W _
    have h := w.reachedTime (by simp [w,ReadTree.flow,ReadTree.root]) (w.followReached W t)
    exact dominate _ x hx ((Nat.le_add_right _ _).trans (h.2.trans ht))
  rw [fixedSum A.s (range a.T) (fun k W => rest (k+1) x (w.follow W t))]
  apply sum_le_sum
  intro k _
  unfold w
  rw [tree.answerLaw η g _ ht (rest (k+1) x)]
  refine (accumulated g ht (k+1) x).trans_eq ?_
  simp [ReadTree.flow,ReadTree.root,Cursor.occupation,Cursor.m,rest,deviation,hyperMean,bad,x]

def extra (v : Cursor K n s) (H : Flags n) :=
  deviation v.m v.occupation H.card (power n 2 3)

theorem unionCost (tree : ReadTree A B a.sel.tree.config) (laws : P2SliceInterface A)
    (η : Flags n) (ht : t ≤ a.T) (F : Flags n → Flags n) (hh : ∀ W, (F W).card ≤ a.hMax) :
    let w := tree.flow η
    fixedMean univ (fun W => stopped (w.follow W t)) A.s+
      fixedMean univ (fun W => extra (w.follow W t) (F W)) A.s ≤ tailCap n a.T a.hMax := by
  intro w
  let D := (univ : Flags n).powersetCard A.s
  let p := fun _ : Flags n => 1/(n.choose A.s:ℝ)
  have eq (G : Flags n → ℝ) :
      (∑ W ∈ D, p W*G W) = fixedMean univ G A.s := by
    unfold D p fixedMean
    rw [← mul_sum,one_div,inv_mul_eq_div,card_univ,Fintype.card_fin]
  have norm : ∑ W ∈ D, p W = 1 := by
    simpa using (eq (fun _ => 1)).trans (fixedUnit _ A.s
      (by rw [card_univ,Fintype.card_fin];have := A.valid.1;omega) 1)
  have hn : 0 < n := by omega
  have u := fixedReadUnion (T:=a.T) (M:=a.hMax) hn (by have := A.valid.1;omega : A.s ≤ n)
    (by have := a.size.1;unfold QuadScale.T;omega) D p (fun _ _ => by unfold p;positivity) norm
    (fun W => (w.follow W t).m) (fun W => (w.follow W t).occupation) (fun W => (F W).card)
  have sizes (W) : 0 < (w.follow W t).m ∧ (w.follow W t).occupation ≤ (w.follow W t).m ∧
      (F W).card ≤ (w.follow W t).m ∧ (F W).card ≤ a.hMax := by
    have r := (room (a:=a) (tree:=tree) (η:=η) (w.followReached W t) ht).1
    have e := (a.room _ _ r).2.1
    change a.hMax+2+(w.follow W t).occupation ≤ (w.follow W t).m at e
    have := hh W
    omega
  rw [← eq (fun W => extra (w.follow W t) (F W))]
  exact (add_le_add (pathUnion tree laws η ht) le_rfl).trans (u (fun W _ => sizes W))
