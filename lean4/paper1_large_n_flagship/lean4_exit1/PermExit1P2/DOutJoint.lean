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

open Quad

def outLevel (v : Cursor K n s) (Z : Space K n (s+2)) :=
  dim Z / v.m.choose (v.occupation+2)

theorem splitJoint (hv : (tree.flow η).reached t v) (ht : t < r.quad.T)
    (h : (tree.flow η).valid 3 r.quad.T) (Z : Space K n (A.s+2)) :
    let w := tree.flow η
    mixMean (w.coin v 2 true) (outLevel (w.child v true) (outChild w v Z true))
      (outLevel (w.child v false) (outChild w v Z false)) = outLevel v Z := by
  intro w
  unfold Flow.coin outChild
  cases ha : w.act v with
  | stop =>
    have hu : w.child v false = v.frozen := by
      unfold Flow.child Cursor.next
      unfold Flow.act at ha
      split <;> grind
    simp [mixMean,hu];rfl
  | skip i =>
    have hi := v.fresh w.L w.cfg w.table (Or.inr ha)
    have hu : w.child v false = v.skip i hi := nextSkip v _ _ false i hi ha
    simp [mixMean,hu];rfl
  | read i =>
    have hi := v.fresh w.L w.cfg w.table (Or.inl ha)
    have hn : i ∉ v.R := fun g => mem_compl.mp hi (mem_union_left _ g)
    have hh : i ∉ v.hits := fun g => hn (v.subset g)
    have c (b : Bool) : w.child v b = v.read i hi b w.L w.cfg := nextRead v _ _ b i hi ha
    have m := h t ht _ hv i ha
    have low := m.lower
    have up := m.upper
    have eq : (v.read i hi true w.L w.cfg).occupation+2 = v.occupation+2-1 := by
      simp only [Cursor.occupation,Cursor.read,ite_true,card_insert_of_notMem hh]
      unfold Cursor.occupation at low
      omega
    have k (b : Bool) : (v.read i hi b w.L w.cfg).m = v.m-1 := by
      simp only [Cursor.m,Cursor.read,card_insert_of_notMem hn];omega
    simp only [c,outLevel,eq,k,ite_true,
      show (v.read i hi false w.L w.cfg).occupation = v.occupation from rfl]
    rw [← Nat.cast_add,
      splitWeight _ _ (by omega) (by omega),pieceSplit]

theorem fromJoint (h : (tree.flow η).valid 3 r.quad.T) (ht : t ≤ r.quad.T)
    (f : Cursor K n A.s → ℝ)
    (lower : ∀ v Z, joint tree η t v Z → f v ≤ outLevel v Z) :
    outMean (tree.flow η) t f ≤ density (A.image B.Y.Y) := by
  induction t generalizing f with
  | zero =>
    have y := lower _ _ .root
    simpa [outMean,ReadTree.flow,ReadTree.root,outLevel,Cursor.m,Cursor.occupation,density] using y
  | succ t ih =>
    apply ih (by omega)
    intro v Z u
    have hv : (tree.flow η).reached t v := by
      clear lower ih ht
      induction u with
      | root => rfl
      | @step j v' _ _ b hu => exact ⟨v',b,hu,rfl⟩
    rw [← splitJoint hv ht h Z]
    have u₀ := (coins hv (by omega) true).2.1
    have u₁ : 0 ≤ 1-(tree.flow η).coin v 2 true := by
      have a := (coins hv (by omega) false).2.1
      unfold Flow.coin at a ⊢
      cases hu : (tree.flow η).act v <;> simp [hu] at a ⊢
      exact a
    exact add_le_add (mul_le_mul_of_nonneg_left (lower _ _ (.step u true)) u₀)
      (mul_le_mul_of_nonneg_left (lower _ _ (.step u false)) u₁)
