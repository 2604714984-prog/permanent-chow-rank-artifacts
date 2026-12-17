module

public import PermExit1P2.Branch

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

universe u
variable {K : Type u} [Field K] {n s : ℕ}

structure Flow (K : Type u) [Field K] (n s : ℕ) where
  root : Cursor K n s
  L : Parent K n
  cfg : TreeConfig n
  table : Flags n

namespace Flow

variable (w : Flow K n s)

def act (v : Cursor K n s) := v.decideAction w.L w.cfg w.table

def child (v : Cursor K n s) (a : Bool) :=
  v.next w.L w.cfg w.table (fun _ => a)

def θ (v : Cursor K n s) := match w.act v with
  | .read _ => v.occupation/(v.m:ℝ)
  | _ => 0

def pay (v : Cursor K n s) := match w.act v with
  | .read i => max (v.delta i 0) 0
  | _ => 0

def transition (f : Cursor K n s → ℝ) (v : Cursor K n s) :=
  mixMean (w.θ v) (f (w.child v true)) (f (w.child v false))

def mean : ℕ → (Cursor K n s → ℝ) → ℝ
  | 0, f => f w.root
  | k+1, f => mean k (w.transition f)

def reached : ℕ → Cursor K n s → Prop
  | 0, v => v = w.root
  | k+1, v => ∃ z a, reached k z ∧ v = w.child z a

def valid (b T : ℕ) :=
  ∀ t < T, ∀ v, w.reached t v → ∀ i, w.act v = .read i → v.LiveBand i b

variable {w} {b T : ℕ}

theorem valid.probability (h : w.valid b T) {t} (ht : t < T) {v} (hv : w.reached t v) :
    0 ≤ w.θ v ∧ w.θ v ≤ 1 := by
  unfold θ
  split
  next i ha =>
    have hg := (h t ht v hv i ha).upper
    have hm : 0 < (v.m:ℝ) := by exact_mod_cast (show 0 < v.m by omega)
    exact ⟨by positivity, (div_le_one hm).mpr (by exact_mod_cast (show v.occupation ≤ v.m by omega))⟩
  · norm_num

theorem valid.mono (h : w.valid b T) {t} (ht : t ≤ T) (f g : Cursor K n s → ℝ)
    (he : ∀ v, w.reached t v → f v ≤ g v) : w.mean t f ≤ w.mean t g := by
  induction t generalizing f g with
  | zero => exact he w.root rfl
  | succ t ih =>
    rw [mean,mean]
    apply ih (by omega)
    intro v hv
    obtain ⟨p,q⟩ := h.probability ht hv
    exact add_le_add (mul_le_mul_of_nonneg_left (he _ ⟨v,true,hv,rfl⟩) p)
      (mul_le_mul_of_nonneg_left (he _ ⟨v,false,hv,rfl⟩) (sub_nonneg.mpr q))

theorem affine (w : Flow K n s) (t : ℕ) (f g : Cursor K n s → ℝ) (a d c : ℝ) :
    w.mean t (fun v => a*f v+d*g v+c) = a*w.mean t f+d*w.mean t g+c := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih =>
    rw [mean, mean, mean, ← ih]
    congr 1
    funext v
    unfold transition mixMean
    ring

theorem const (w : Flow K n s) (t : ℕ) (a : ℝ) : w.mean t (fun _ => a) = a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [mean,← show (fun _ : Cursor K n s => a) = w.transition (fun _ => a) by
      funext v; unfold transition mixMean;ring]
    exact ih

theorem valid.lower (h : w.valid b T) (start : -(b:ℝ)/n ≤ w.root.gap b)
    {t} (ht : t ≤ T) (v) (hv : w.reached t v) : -(b:ℝ)/n ≤ v.gap b := by
  induction t generalizing v with
  | zero => rw [reached] at hv; rwa [hv]
  | succ t ih =>
    obtain ⟨z,a,hz,rfl⟩ := hv
    have g := ih (by omega) z hz
    unfold child Cursor.next
    split
    · exact g
    · exact g
    · next i ha => exact z.justStoppedBound i _ w.L w.cfg b (h t ht z hz i ha) a

theorem valid.nonneg (h : w.valid b T) (start : -(b:ℝ)/n ≤ w.root.gap b)
    {t} (ht : t ≤ T) (v) (hv : w.reached t v) : 0 ≤ v.shifted b := by
  have g := h.lower start ht v hv
  unfold Cursor.shifted
  have e := div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) b] :
    (b:ℝ) ≤ 2*b+4) (Nat.cast_nonneg (α:=ℝ) n)
  rw [neg_div] at g
  linarith

theorem valid.step (h : w.valid b T) (start : -(b:ℝ)/n ≤ w.root.gap b)
    {D : ℝ} (hd : 22*(b:ℝ) ≤ D) {t} (ht : t < T) (v) (hv : w.reached t v) :
    w.transition (fun z => z.shifted b) v ≤ (1+D/n)*v.shifted b - b/(n:ℝ)*w.pay v := by
  have hp := h.nonneg start ht.le v hv
  have hc := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) n)) hp
  have hg : 0 ≤ D := le_trans (by positivity) hd
  have he : 0 ≤ D/n*v.shifted b := by positivity
  unfold transition θ pay child Cursor.next act
  split
  · next i hi =>
      split <;> try grind
      rename_i j hj
      have eq : i = j := by grind
      subst j
      have z := v.liveExpected i (v.fresh w.L w.cfg w.table (Or.inl hi))
        w.L w.cfg b (h t ht v hv i hi)
      simp only [div_eq_mul_inv] at z hc ⊢
      linarith only [hc,z]
  · simp only [mixMean,zero_mul,one_mul,zero_add,mul_zero,sub_zero]
    split <;> try grind
    all_goals change v.shifted b ≤ _
    all_goals linarith


theorem valid.budget (h : w.valid b T) (start : -(b:ℝ)/n ≤ w.root.gap b)
    {D C : ℝ} (hb : 0 < b) (hd : 22*(b:ℝ) ≤ D) (hc : w.root.shifted b ≤ C/n)
    (disc : 1/2 ≤ ((1+D/n)^T)⁻¹) (t : ℕ) (ht : t ≤ T) :
    w.mean t (fun v => |v.gap b|) ≤ (2*C+2*b+4)/n ∧
      ∑ i ∈ range t, w.mean i w.pay ≤ 2*C/b := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := w.cfg.horizon;omega)
  let H := fun k => w.mean k (fun v => v.shifted b)
  let P := fun k => w.mean k w.pay
  have hp : ∀ i < T, 0 ≤ P i := by
    intro i hi
    apply (w.const i 0).symm.trans_le
    apply h.mono hi.le
    intro v _
    unfold pay
    split
    · exact le_max_right _ _
    · exact le_rfl
  have hh : ∀ i ≤ T, 0 ≤ H i := by
    intro i hi
    apply (w.const i 0).symm.trans_le
    exact h.mono hi _ _ (h.nonneg start hi)
  have step : ∀ i < T, H (i+1) ≤ (1+D/n)*H i - b/(n:ℝ)*P i := by
    intro i hi
    have g := h.mono hi.le _ _ (h.step start hd hi)
    simp only [sub_eq_add_neg, ← neg_mul] at g
    have e := w.affine i (fun v => v.shifted b) w.pay (1+D/n) (-(b/(n:ℝ))) 0
    simp only [add_zero] at e
    rw [e] at g
    unfold H P
    rw [mean,sub_eq_add_neg,← neg_mul]
    exact g
  obtain ⟨ha,hp'⟩ := prefixBudget H P hn (by exact_mod_cast hb)
    ((show (0:ℝ) ≤ 22*b by positivity).trans hd) hc hp hh step disc t ht
  refine ⟨?_,hp'⟩
  let c := (2*(b:ℝ)+4)/n
  have he : ∀ v, w.reached t v → |v.gap b| ≤ 1*v.shifted b+0*w.pay v+c := by
    intro v hv
    have hx := h.nonneg start ht v hv
    change 0 ≤ v.gap b+c at hx
    have hc' : 0 ≤ c := by unfold c;positivity
    change |v.gap b| ≤ 1*(v.gap b+c)+0*w.pay v+c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have g := h.mono ht _ _ he
  rw [affine] at g
  unfold H at ha
  unfold c at g
  simp only [div_eq_mul_inv] at g ha ⊢
  linarith

end Flow

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}
    {src : P2NumericInterface} {e : EndPlan src}

def ReadTree.flow {cfg : TreeConfig n} (tree : ReadTree A B cfg) (ξ : Flags n) :
    Flow K n A.s := ⟨tree.root,L,cfg,ξ⟩

def RootCap (w : Flow K n s) {b} (m : MomentScale src n b) :=
  -(b:ℝ)/n ≤ w.root.gap b ∧ w.root.shifted b ≤ m.caps.K/n

theorem sameTreeDiscount (r : TreeScale n e) (tree : ReadTree A B r.config)
    (ξ : Flags n) (live₃ : (tree.flow ξ).valid 3 r.T)
    (liveLong : (tree.flow ξ).valid (e.span.L+3) r.T)
    (cap₃ : RootCap (tree.flow ξ) r.threeFine) (capLong : RootCap (tree.flow ξ) r.longFine)
    (t : ℕ) (ht : t ≤ r.T) :
    let w := tree.flow ξ
    w.mean t (fun v => |v.gap 3|) ≤ (2*r.threeFine.caps.K+2*3+4)/n ∧
    w.mean t (fun v => |v.gap (e.span.L+3)|) ≤
      (2*r.longFine.caps.K+2*((e.span.L:ℝ)+3)+4)/n ∧
    ∑ i ∈ range t, w.mean i w.pay ≤ e.base.caps.read := by
  have a := live₃.budget cap₃.1 (by decide) r.threeFine.driftBound.1 cap₃.2 r.discount.1 t ht
  have d := liveLong.budget capLong.1 (by omega) r.longFine.driftBound.1 capLong.2 r.discount.2 t ht
  push_cast at a d
  exact ⟨a.1,d.1,a.2.trans_eq r.readCost⟩
