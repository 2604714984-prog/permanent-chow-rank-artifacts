module

public import PermExit1P2.ReturnTilt
public import PermExit1P2.LeafAverage

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

def outStep (w : Flow K n s) (f : Cursor K n s → ℝ) (v : Cursor K n s) :=
  mixMean (w.coin v 2 true) (f (w.child v true)) (f (w.child v false))

def outMean (w : Flow K n s) : ℕ → (Cursor K n s → ℝ) → ℝ
  | 0, f => f w.root
  | k+1, f => outMean w k (outStep w f)

theorem outLinear (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) (a b : ℝ) :
    outMean w t (fun v => a*f v+b*g v) = a*outMean w t f+b*outMean w t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [outMean,outMean,outMean,← ih]
    congr 1
    funext v
    unfold outStep mixMean
    ring

theorem outMinus (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) :
    outMean w t (fun v => f v-g v) = outMean w t f-outMean w t g := by
  simpa [sub_eq_add_neg] using outLinear w t f g 1 (-1)

theorem outPlus (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) :
    outMean w t (fun v => f v+g v) = outMean w t f+outMean w t g := by
  simpa using outLinear w t f g 1 1

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

theorem coins (hv : (tree.flow η).reached t v) (ht : t ≤ r.quad.T) (b : Bool) :
    let w := tree.flow η
    0 ≤ w.coin v 0 b ∧ 0 ≤ w.coin v 2 b ∧
    (1-8/(n:ℝ))*w.coin v 0 b ≤ w.coin v 2 b ∧
      w.coin v 2 b ≤ (1+8/(n:ℝ))*w.coin v 0 b := by
  intro w
  obtain ⟨u,lo,hi⟩ := actualRoom hv ht
  obtain ⟨p,q⟩ := w.changeCoin v lo (by omega) b
  have m := r.weights _ _ u
  have g : 0 ≤ w.tilt v b ∧ 1-8/(n:ℝ) ≤ w.tilt v b ∧ w.tilt v b ≤ 1+8/(n:ℝ) := by
    dsimp only at m
    have a : 0 ≤ 8/(n:ℝ) := by positivity
    unfold Flow.tilt
    split
    · split
      · exact ⟨by linarith,by linarith,m.2.2.2.2⟩
      · exact ⟨m.1.le,m.2.2.2.1,by linarith⟩
    · exact ⟨zero_le_one,by linarith,by linarith⟩
  rw [q,mul_comm]
  exact ⟨p,mul_nonneg g.1 p,mul_le_mul_of_nonneg_right g.2.1 p,
    mul_le_mul_of_nonneg_right g.2.2 p⟩

omit [CharZero K] in
theorem meanPair (w : Flow K n s) (f : Cursor K n s → ℝ) (x : Cursor K n s) :
    w.transition f x = w.coin x 0 true*f (w.child x true) +
      w.coin x 0 false*f (w.child x false) ∧
    outStep w f x = w.coin x 2 true*f (w.child x true) +
      w.coin x 2 false*f (w.child x false) := by
  unfold Flow.transition Flow.θ outStep Flow.coin mixMean
  cases w.act x <;> simp

theorem outMono (ht : t ≤ r.quad.T) (f g : Cursor K n A.s → ℝ)
    (h : ∀ v, (tree.flow η).reached t v → f v ≤ g v) :
    outMean (tree.flow η) t f ≤ outMean (tree.flow η) t g := by
  induction t generalizing f g with
  | zero => exact h _ rfl
  | succ t ih =>
    apply ih (by omega)
    intro x hx
    rw [(meanPair _ _ _).2,(meanPair _ _ _).2]
    exact add_le_add (mul_le_mul_of_nonneg_left (h _ ⟨_,true,hx,rfl⟩)
      (coins hx (by omega) true).2.1) (mul_le_mul_of_nonneg_left (h _ ⟨_,false,hx,rfl⟩)
      (coins hx (by omega) false).2.1)
