module

public import PermExit1P2.ReturnPath

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : ReturnScale n e}

variable {tree : ReadTree A B r.quad.sel.tree.config} {ξ : Flags n}

theorem actualOutput {t v} (hv : (tree.flow ξ).reached t v) (ht : t ≤ r.quad.T)
    {i : Fin n} (h : (tree.flow ξ).act v = .read i) :
    let w := tree.flow ξ
    mixMean (((v.occupation:ℝ)+2)/v.m) ((w.child v true).level 0) ((w.child v false).level 0) =
      v.level 0+2*v.delta i 0/v.m := by
  have a := actualRoom hv ht
  have b := a.2.1
  have c := a.2.2
  have f := v.weighted i 0 b (by omega)
  have he : v.decideAction L r.quad.sel.tree.config ξ = .read i := h
  have hi := v.fresh L r.quad.sel.tree.config ξ (Or.inl he)
  have g := v.childLevels i hi L r.quad.sel.tree.config 0 b
  dsimp only
  have u (b : Bool) : (tree.flow ξ).child v b = v.read i hi b L r.quad.sel.tree.config := by
    unfold Flow.child ReadTree.flow Cursor.next
    dsimp only
    split <;> grind
  rw [u,u,g.1,g.2,outputMean]
  simpa only [localGap,Nat.cast_zero,add_zero,Cursor.delta,Cursor.present,Cursor.absent] using
    congrArg (fun x => x+2*v.delta i 0/v.m) f

theorem actualRatio (r : ReturnScale n e) (tree : ReadTree A B r.quad.sel.tree.config)
    (ξ : Flags n) (a : ℕ → Bool) (k : ℕ) (hk : k ≤ r.quad.T) :
    let w := tree.flow ξ
    let p := w.likelihood a k 0
    let q := w.likelihood a k 2
    0 ≤ p ∧ (p = 0 → q = 0) ∧
      (0 < p → 0 < q ∧ 1-8*k/(n:ℝ) ≤ q/p ∧ q/p ≤ 1+16*k/(n:ℝ)) := by
  let w := tree.flow ξ
  let f := fun t => w.tilt (w.walk a t) (a t)
  have u : ∀ t < k, 0 < f t ∧ 1-8/(n:ℝ) ≤ f t ∧ f t ≤ 1+8/(n:ℝ) := by
    intro t ht
    have g := r.weights _ _ (actualRoom (tree:=tree) (r:=r) (ξ:=ξ)
      (w.walkReached a t) (ht.le.trans hk)).1
    have np : 0 ≤ 8/(n:ℝ) := by positivity
    dsimp only at g
    unfold f Flow.tilt
    split
    · split
      · exact ⟨by linarith,by linarith,g.2.2.2.2⟩
      · exact ⟨g.1,g.2.2.2.1,by linarith⟩
    · exact ⟨by norm_num,by linarith,by linarith⟩
  have he : ∀ t < k, 0 ≤ w.coin (w.walk a t) 0 (a t) ∧
      w.coin (w.walk a t) 2 (a t) = w.coin (w.walk a t) 0 (a t)*f t := by
    intro t ht
    obtain ⟨_,lo,hi⟩ := actualRoom (tree:=tree) (r:=r) (ξ:=ξ)
      (w.walkReached a t) (ht.le.trans hk)
    exact w.changeCoin _ lo (by omega) _
  have hg : 0 ≤ w.likelihood a k 0 := prod_nonneg fun t h => (he t (mem_range.mp h)).1
  have eq : w.likelihood a k 2 = w.likelihood a k 0 * ∏ j ∈ range k, f j := by
    rw [Flow.likelihood,Flow.likelihood,← prod_mul_distrib]
    exact prod_congr rfl fun j hj => (he j (mem_range.mp hj)).2
  have pos : 0 < ∏ j ∈ range k, f j := prod_pos fun t h => (u t (mem_range.mp h)).1
  have up := shortPower (show 0 ≤ 8/(n:ℝ) by positivity)
    (T:=r.quad.T) (r.change.1.trans_eq (by ring)) hk
  have ub : ∏ j ∈ range k, f j ≤ 1+16*k/(n:ℝ) :=
    (prod_le_prod₀ (fun j hj => (u j (mem_range.mp hj)).1.le)
      (fun j hj => (u j (mem_range.mp hj)).2.2)).trans
      (by rw [prod_const,card_range]; exact up.trans_eq (by ring))
  have lb (i : ℕ) (hi : i ≤ k) : 1-8*i/(n:ℝ) ≤ ∏ j ∈ range i, f j := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [prod_range_succ,Nat.cast_succ]
      obtain ⟨p,d,_⟩ := u i hi
      have g := mul_le_mul_of_nonneg_right (ih (by omega)) p.le
      have y : 0 ≤ 8*i/(n:ℝ) := by positivity
      by_cases m : f i ≤ 1
      · have t := mul_le_mul_of_nonneg_left m y
        rw [mul_add,mul_one,add_div]
        linarith only [g,d,t]
      have z : 0 ≤ ∏ j ∈ range i, f j :=
        prod_nonneg fun j hj => (u j (by have := mem_range.mp hj;omega)).1.le
      exact (show 1-8*((i:ℝ)+1)/n ≤ 1-8*i/(n:ℝ) by
        rw [mul_add,add_div];linarith [show 0 ≤ 8/(n:ℝ) by positivity]).trans
        ((ih (by omega)).trans (le_mul_of_one_le_right z (le_of_not_ge m)))
  change 0 ≤ w.likelihood a k 0 ∧ _
  refine ⟨hg,fun z => eq.trans (by rw [z,zero_mul]),fun hp => ?_⟩
  have hq := eq.symm ▸ mul_pos hp pos
  have id : w.likelihood a k 2 / w.likelihood a k 0 = ∏ j ∈ range k, f j := by
    rw [eq,mul_div_cancel_left₀ _ hp.ne']
  exact ⟨hq,(lb k le_rfl).trans_eq id.symm,id.trans_le ub⟩

