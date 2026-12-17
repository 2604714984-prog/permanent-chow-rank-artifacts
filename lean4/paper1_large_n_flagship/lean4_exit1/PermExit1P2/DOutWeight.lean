module

public import PermExit1P2.DOutMean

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

omit [CharZero K] in
theorem outScale (w : Flow K n s) (k : ℕ) (f : Cursor K n s → ℝ) (a : ℝ) :
    outMean w k (fun v => a*f v) = a*outMean w k f := by
  simpa using outLinear w k f f a 0

theorem coinOrder (r : ReturnScale n z) : 0 ≤ 1-8/(n:ℝ) := by
  have h := r.quad.size.2.1
  have m : (sam/2)^2 ≤ 1 := pow_le_one₀ samHalfRange.1.le (by linarith [samHalfRange.2])
  have u := h.trans (mul_le_of_le_one_left (by positivity) m)
  exact sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))

theorem outPowers (ht : t ≤ r.quad.T) (f : Cursor K n A.s → ℝ)
    (h : ∀ v, (tree.flow η).reached t v → 0 ≤ f v) :
    let w := tree.flow η
    (1-8/(n:ℝ))^t*w.mean t f ≤ outMean w t f ∧
      outMean w t f ≤ (1+8/(n:ℝ))^t*w.mean t f := by
  intro w
  induction t generalizing f with
  | zero => simp [outMean,Flow.mean]
  | succ t ih =>
    let a := 1-8/(n:ℝ)
    let b := 1+8/(n:ℝ)
    let g := w.transition f
    have h₀ : t ≤ r.quad.T := by omega
    have k (v) (hv : w.reached t v) :
        0 ≤ g v ∧ a*g v ≤ outStep w f v ∧ outStep w f v ≤ b*g v := by
      have u (j : Bool) : 0 ≤ f (w.child v j) := h _ ⟨_,j,hv,rfl⟩
      have l (j : Bool) := coins hv h₀ j
      unfold g
      rw [(meanPair w f v).1,(meanPair w f v).2,mul_add,mul_add]
      simp only [← mul_assoc]
      exact ⟨add_nonneg (mul_nonneg (l true).1 (u true)) (mul_nonneg (l false).1 (u false)),
        add_le_add (mul_le_mul_of_nonneg_right (l true).2.2.1 (u true))
          (mul_le_mul_of_nonneg_right (l false).2.2.1 (u false)),
        add_le_add (mul_le_mul_of_nonneg_right (l true).2.2.2 (u true))
          (mul_le_mul_of_nonneg_right (l false).2.2.2 (u false))⟩
    obtain ⟨l,u⟩ := ih h₀ g (fun v hv => (k v hv).1)
    have m := outMono (tree:=tree) (η:=η) h₀ (fun v => a*g v) (outStep w f)
      (fun v hv => (k v hv).2.1)
    have q := outMono (tree:=tree) (η:=η) h₀ (outStep w f) (fun v => b*g v)
      (fun v hv => (k v hv).2.2)
    rw [outScale] at m q
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left l (coinOrder r)).trans m,
      q.trans (mul_le_mul_of_nonneg_left u (by unfold b;positivity))⟩

def distortion (r : ReturnScale n z) := 16*(r.quad.T:ℝ)/n

theorem outCompare (live : (tree.flow η).valid 3 r.quad.T) (ht : t ≤ r.quad.T)
    (f : Cursor K n A.s → ℝ) (h : ∀ v, (tree.flow η).reached t v → 0 ≤ f v) :
    let w := tree.flow η
    (1-distortion r)*w.mean t f ≤ outMean w t f ∧
      outMean w t f ≤ (1+distortion r)*w.mean t f := by
  intro w
  have nn : 0 ≤ w.mean t f := (w.const t 0).symm.trans_le (live.mono ht _ _ h)
  obtain ⟨a,b⟩ := outPowers ht f h
  have d := (show 1-distortion r ≤ 1-8*r.quad.T/(n:ℝ) by
    unfold distortion
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)) _).trans r.change.2.1
  have u := d.trans (pow_le_pow_of_le_one (coinOrder r)
    (sub_le_self _ (by positivity)) ht)
  have v := (pow_le_pow_right₀ (show 1 ≤ 1+8/(n:ℝ) by
    exact le_add_of_nonneg_right (by positivity)) ht).trans r.change.1
  exact ⟨(mul_le_mul_of_nonneg_right u nn).trans a,b.trans (mul_le_mul_of_nonneg_right v nn)⟩
