module

public import PermExit1P2.DOutWeight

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

def readLoss (v : Cursor K n s) := |v.gap 3|+10/n

def bottom (v : Cursor K n s) := v.level 0

omit [CharZero K] in
theorem readLossPos (v : Cursor K n s) : 0 ≤ readLoss v := by
  unfold readLoss
  positivity

theorem readPoint (hv : (tree.flow η).reached t v) (ht : t < r.quad.T)
    (live : (tree.flow η).valid 3 r.quad.T) :
    let w := tree.flow η
    bottom v + 2/(n:ℝ)*(w.pay v-6*readLoss v) ≤ outStep w bottom v := by
  intro w
  have q : 0 ≤ 2/(n:ℝ) := by positivity
  have m := readLossPos v
  have p : bottom v+2/(n:ℝ)*(0-6*readLoss v) ≤ bottom v := by
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos q (by linarith))
  unfold Flow.pay outStep Flow.coin
  cases h : w.act v with
  | stop =>
    have hu : w.child v false = v.frozen := by
      unfold Flow.child Cursor.next
      unfold Flow.act at h
      split <;> grind
    simp only [mixMean,ite_true,zero_mul,sub_zero,one_mul,zero_add,hu]
    exact p
  | skip i =>
    have hi := v.fresh w.L w.cfg w.table (Or.inr h)
    have hu : w.child v false = v.skip i hi := nextSkip v _ _ false i hi h
    simp only [mixMean,ite_true,zero_mul,sub_zero,one_mul,zero_add,hu]
    exact p
  | read i =>
    have b := live t ht _ hv i h
    have neg := b.step.basic.2.2.1
    rw [v.weighted i 3 b.lower b.upper,v.weighted i 0 b.lower (by have := b.upper;omega)] at neg
    have neg' : max (-(v.delta i 0)) 0 ≤ 3*readLoss v := by
      refine neg.trans (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self _) ?_) (by norm_num))
      norm_num [div_eq_mul_inv]
    have g := actualOutput hv ht.le h
    simp only [ite_true, Nat.cast_ofNat,bottom]
    rw [g,add_le_add_iff_left]
    have hm : (v.m:ℝ) ≤ n := by exact_mod_cast Nat.sub_le n v.R.card
    have hp : 0 < (v.m:ℝ) := b.step.positive
    have hn := hp.trans_le hm
    have lo : 2/(n:ℝ) ≤ 2/(v.m:ℝ) := div_le_div_of_nonneg_left (by norm_num) hp hm
    have up : 2/(v.m:ℝ) ≤ 2*(2/(n:ℝ)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ hp hn]
      linarith [b.remaining]
    rw [← div_mul_eq_mul_div]
    by_cases a : 0 ≤ v.delta i 0
    · rw [max_eq_left a]
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) q).trans
        (mul_le_mul_of_nonneg_right lo a)
    · rw [max_eq_right (le_of_not_ge a)]
      have y := (le_max_left _ _).trans neg'
      linarith only [mul_le_mul_of_nonneg_left y (by positivity : 0 ≤ 2/(v.m:ℝ)),
        mul_le_mul_of_nonneg_right up m]

def gapBill (z : EndPlan src) (n : ℕ) := (2*z.base.caps.K+20)/n

theorem meanLoss (live : (tree.flow η).valid 3 r.quad.T) (ht : t ≤ r.quad.T)
    (three : TableLaw tree r.quad.sel.tree.threeFine) :
    (tree.flow η).mean t readLoss ≤ gapBill z n := by
  let w := tree.flow η
  have g := (three η t ht).2.1
  have k : r.quad.sel.tree.threeFine.caps.K = z.base.caps.K := by
    linarith only [r.quad.sel.tree.readCost,z.base.read.1]
  rw [k,tree.answerLaw η live t ht (fun v => |v.gap 3|)] at g
  have a := w.affine t (fun v => |v.gap 3|) bottom 1 0 (10/n)
  simp only [one_mul,zero_mul,add_zero] at a
  exact a.trans_le ((add_le_add g (le_refl (10/(n:ℝ)))).trans_eq (by
    unfold gapBill
    push_cast
    ring))

def stepBill (r : ReturnScale n z) := 6*(1+distortion r)*gapBill z n

theorem gainStep (live : (tree.flow η).valid 3 r.quad.T) (ht : t < r.quad.T)
    (three : TableLaw tree r.quad.sel.tree.threeFine) :
    let w := tree.flow η
    outMean w t bottom + 2/(n:ℝ)*((1-distortion r)*tree.fee t η Flow.pay-stepBill r) ≤
      outMean w (t+1) bottom := by
  intro w
  have p (v : Cursor K n A.s) (_ : w.reached t v) : 0 ≤ w.pay v := by
    unfold Flow.pay
    split
    · exact le_max_right _ _
    · exact le_rfl
  have a := (outCompare live ht.le w.pay p).1
  rw [← tree.answerLaw η live t ht.le w.pay] at a
  have b := (outCompare live ht.le readLoss (fun v _ => readLossPos v)).2
  have u : outMean w t readLoss ≤ (1+distortion r)*gapBill z n :=
    b.trans (mul_le_mul_of_nonneg_left (meanLoss live ht.le three)
      (by unfold distortion;positivity))
  have e : (1-distortion r)*tree.fee t η Flow.pay-stepBill r ≤
      outMean w t w.pay-6*outMean w t readLoss :=
    sub_le_sub a ((mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 6)).trans_eq
      (by unfold stepBill;ring))
  have h := outMono (tree:=tree) (η:=η) ht.le
    (fun v => bottom v + 2/(n:ℝ)*(w.pay v-6*readLoss v)) (outStep w bottom)
    (fun _ hv => readPoint hv ht live)
  rw [outPlus,outScale,outMinus,outScale] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left e (by positivity))).trans h
