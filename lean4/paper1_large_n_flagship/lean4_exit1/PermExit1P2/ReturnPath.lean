module

public import PermExit1P2.UniformLeaves
public import PermExit1P2.Terminal

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ} {src : P2NumericInterface} {e : EndPlan src}

theorem shortPower {a : ℝ} {k T : ℕ} (ha : 0 ≤ a) (h : (1+a)^T ≤ 1+2*a*T) (hk : k ≤ T) :
    (1+a)^k ≤ 1+2*a*k := by
  by_contra! f
  have g : 2 < (1+a)^k := by
    by_contra! b
    have u (j : ℕ) (hj : j ≤ k) : (1+a)^j ≤ 1+2*a*j := by
      induction j with
      | zero => simp
      | succ i ih =>
        have le := (pow_le_pow_right₀ (show 1 ≤ 1+a by linarith) (Nat.le_of_succ_le hj)).trans b
        rw [pow_succ,Nat.cast_succ]
        linarith only [ih (by omega),mul_le_mul_of_nonneg_right le ha]
    exact f.not_ge (u k le_rfl)
  apply h.not_gt
  clear h
  induction T, hk using Nat.le_induction with
  | base => exact f
  | succ j h' ih =>
    have le := g.trans_le (pow_le_pow_right₀ (show 1 ≤ 1+a by linarith) h')
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right le.le ha]

namespace Flow

variable (w : Flow K n s)

def walk (a : ℕ → Bool) : ℕ → Cursor K n s
  | 0 => w.root
  | t+1 => w.child (walk a t) (a t)

theorem walkReached (a : ℕ → Bool) (t : ℕ) : w.reached t (w.walk a t) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ⟨_,a t,ih,rfl⟩

def coin (v : Cursor K n s) (j : ℕ) (yes : Bool) :=
  match w.act v with
  | .read _ => if yes then ((v.occupation:ℝ)+j)/v.m else 1-((v.occupation:ℝ)+j)/v.m
  | _ => if yes then (0:ℝ) else 1

def likelihood (a : ℕ → Bool) (t j : ℕ) :=
  ∏ l ∈ range t, w.coin (w.walk a l) j (a l)

def tilt (v : Cursor K n s) (yes : Bool) :=
  match w.act v with
  | .read _ => if yes then ((v.occupation:ℝ)+2)/v.occupation else
      ((v.m:ℝ)-v.occupation-2)/((v.m:ℝ)-v.occupation)
  | _ => 1

theorem changeCoin (v : Cursor K n s) (lo : 0 < v.occupation) (hi : v.occupation < v.m)
    (a : Bool) :
    0 ≤ w.coin v 0 a ∧ w.coin v 2 a = w.coin v 0 a*w.tilt v a := by
  have p : (0:ℝ) < v.occupation := by exact_mod_cast lo
  have h : (v.occupation:ℝ) < v.m := by exact_mod_cast hi
  have pm := p.trans h
  have d := sub_pos.mpr h
  unfold coin tilt
  split
  · cases a <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,
      Nat.cast_ofNat,add_zero]
    · refine ⟨sub_nonneg.mpr (div_le_one pm |>.mpr h.le),?_⟩
      field_simp
      ring
    · exact ⟨by positivity,by field_simp⟩
  · simp;split <;> norm_num

end Flow

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {r : ReturnScale n e}

variable {tree : ReadTree A B r.quad.sel.tree.config} {ξ : Flags n}

theorem actualRoom {t v} (hv : (tree.flow ξ).reached t v) (ht : t ≤ r.quad.T) :
    reachable n r.quad.T v.m v.occupation ∧ 0 < v.occupation ∧ v.occupation+2 ≤ v.m := by
  obtain ⟨_,hh⟩ := (tree.flow ξ).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv
  have hl : v.R.card ≤ r.quad.T := by omega
  have hz := (r.quad.sel.tree.reserveSpan A.valid.2 hl (card_le_card v.subset)
    (b:=3) (by omega)).2.2.1
  have hw : reachable n r.quad.T v.m v.occupation :=
    ⟨v.R.card,A.s,v.hits.card,hl,A.valid.2,card_le_card v.subset,v.remaining,
      Nat.sub_add_cancel hz.le⟩
  obtain ⟨hh₁,hh₂,_⟩ := r.quad.room _ _ hw
  exact ⟨hw,by omega,by omega⟩

