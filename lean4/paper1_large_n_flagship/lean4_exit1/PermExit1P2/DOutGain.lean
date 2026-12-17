module

public import PermExit1P2.DOutStep

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

theorem summedGain (live : (tree.flow η).valid 3 r.quad.T) (ht : t ≤ r.quad.T)
    (three : TableLaw tree r.quad.sel.tree.threeFine) :
    density B.Y.Y + 2/(n:ℝ)*((1-distortion r)*(∑ j ∈ range t, tree.fee j η Flow.pay)-
      t*stepBill r) ≤ outMean (tree.flow η) t bottom := by
  induction t with
  | zero =>
    simp only [range_zero,sum_empty,Nat.cast_zero,zero_mul,mul_zero,sub_zero,add_zero,outMean]
    simp [ReadTree.flow,bottom,Cursor.level,ReadTree.root,Cursor.m,Cursor.occupation,tree.start,
      powerPiece,density]
  | succ t ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [gainStep live ht three,ih (by omega)]

theorem rootPay (live : (tree.flow η).valid 3 r.quad.T)
    (root : ∃ i, (tree.flow η).act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0) :
    z.base.caps.bias ≤ ∑ j ∈ range r.quad.sel.tree.opening.data.T, tree.fee j η Flow.pay := by
  obtain ⟨i,h,g⟩ := root
  apply le_trans _ (single_le_sum (f:=fun j => tree.fee j η Flow.pay)
    (fun j _ => (tree.feeNonneg η j).1) (mem_range.mpr r.quad.sel.tree.opening.length.1))
  unfold ReadTree.fee
  rw [tree.answerLaw η live 0 (by omega) (tree.flow η).pay,Flow.mean]
  change _ ≤ (tree.flow η).pay tree.root
  unfold Flow.pay
  rw [h]
  exact g.trans (le_max_left _ _)

theorem stepBillPos (r : ReturnScale n z) : 0 ≤ stepBill r := by
  have p := z.base.read.2
  rw [z.base.read.1] at p
  have q : 0 < z.base.caps.K := by linarith
  unfold stepBill distortion gapBill
  positivity

def readBill (r : ReturnScale n z) :=
  distortion r*z.base.caps.read + r.quad.T*stepBill r

theorem readReturn (live : (tree.flow η).valid 3 r.quad.T)
    (ht : t ≤ trialLimit n)
    (three : TableLaw tree r.quad.sel.tree.threeFine)
    (root : ∃ i, (tree.flow η).act tree.root = .read i ∧ z.base.caps.bias ≤ tree.root.delta i 0) :
    density B.Y.Y + 2/(n:ℝ)*(z.base.caps.bias+tree.readTotal t η-readBill r) ≤
      outMean (tree.flow η) (atTime r.quad t) bottom := by
  let k := atTime r.quad t
  have u : k ≤ r.quad.T := Nat.add_le_add_left ht _
  have cap : ∑ j ∈ range k, tree.fee j η Flow.pay ≤ z.base.caps.read := (three η k u).2.2
  have pay : z.base.caps.bias+tree.readTotal t η ≤ ∑ j ∈ range k, tree.fee j η Flow.pay := by
    unfold k atTime
    rw [sum_range_add]
    exact add_le_add (rootPay live root) le_rfl
  apply le_trans _ (summedGain live u three)
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have a := mul_le_mul_of_nonneg_left cap (by unfold distortion;positivity : 0 ≤ distortion r)
  have b := mul_le_mul_of_nonneg_right (show (k:ℝ) ≤ r.quad.T by exact_mod_cast u) (stepBillPos r)
  unfold readBill
  linarith only [a,b,pay]
