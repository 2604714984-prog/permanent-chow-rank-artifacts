module

public import PermExit1P2.OpenUnion

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ} {cfg : TreeConfig n}

def stake (v : Cursor K n s) (i : Fin n) := max (v.delta i 0) 0

def skipFee (w : Flow K n s) (v : Cursor K n s) :=
  match w.act v with
  | .skip i => stake v i
  | _ => 0

def offered (L : Parent K n) (cfg : TreeConfig n) (v : Cursor K n s) (i : Fin n) :=
  if v.clock < cfg.opening + trialLimit n ∧ forcedMean L v.R cfg.rates.ρ ≤ cfg.rates.stop then
    if h : v.free.Nonempty then if v.choose h = i then stake v i else 0 else 0
  else 0

theorem offerFree (L : Parent K n) (cfg : TreeConfig n) (v : Cursor K n s) (i : Fin n)
    (h : i ∉ v.free) : offered L cfg v i = 0 := by
  unfold offered
  split
  · split
    · next a =>
      rw [ite_eq_right (show v.choose a ≠ i by
        intro e
        exact h (e ▸ (v.strategy a).1))]
    · rfl
  · rfl

theorem offerSplit (w : Flow K n s) (v : Cursor K n s) (ht : w.cfg.opening ≤ v.clock) :
    w.pay v = ∑ i, (if i ∈ w.table then offered w.L w.cfg v i else 0) ∧
    skipFee w v = ∑ i, (if i ∈ w.table then 0 else offered w.L w.cfg v i) := by
  unfold Flow.pay skipFee Flow.act Cursor.decideAction offered
  by_cases h : v.clock < w.cfg.opening + trialLimit n ∧ forcedMean w.L v.R w.cfg.rates.ρ ≤ w.cfg.rates.stop
  · by_cases a : v.free.Nonempty
    · simp only [h,and_self,ite_true,a,dite_true,not_lt.mpr ht,false_or]
      have e : ∀ i, (if i ∈ w.table then if v.choose a = i then stake v i else 0 else 0) =
          if v.choose a = i then (if i ∈ w.table then stake v i else 0) else 0 := by
        intro i;split <;> split <;> simp_all
      have f : ∀ i, (if i ∈ w.table then 0 else if v.choose a = i then stake v i else 0) =
          if v.choose a = i then (if i ∈ w.table then 0 else stake v i) else 0 := by
        intro i;split <;> split <;> simp_all
      simp only [e,f,sum_ite_eq,mem_univ,ite_true]
      by_cases mem : v.choose a ∈ w.table <;> simp [mem,stake]
    · simp [h,a]
  · simp [h]

theorem freshEarlier (v : Cursor K n s) (ξ : Flags n) (ans : Fin n → Bool)
    (i : Fin n) (hi : i ∈ (v.next L cfg ξ ans).free) :
    i ∈ v.free ∧ (∀ j, v.decideAction L cfg ξ = .read j ∨
      v.decideAction L cfg ξ = .skip j → j ≠ i) := by
  unfold Cursor.next at hi
  split at hi
  · exact ⟨hi,by grind⟩
  · simp only [Cursor.free,Cursor.skip,mem_compl,mem_union,mem_insert] at hi
    unfold Cursor.free
    simp only [mem_compl,mem_union]
    grind
  · simp only [Cursor.free,Cursor.read,mem_compl,mem_union,mem_insert] at hi
    unfold Cursor.free
    simp only [mem_compl,mem_union]
    grind

theorem untriedNext (v : Cursor K n s) (ξ η : Flags n) (ans : Fin n → Bool)
    (i : Fin n) (eq : ∀ j, j ≠ i → (j ∈ ξ ↔ j ∈ η))
    (hi : i ∈ (v.next L cfg ξ ans).free) :
    v.next L cfg η ans = v.next L cfg ξ ans := by
  have h := (freshEarlier v ξ ans i hi).2
  have a : v.decideAction L cfg ξ = v.decideAction L cfg η := by
    unfold Cursor.decideAction at h ⊢
    split
    · next ok =>
      split
      · next hf =>
        have ne : v.choose hf ≠ i := by
          apply h
          simp only [ok,hf,and_self,ite_true,dite_true]
          split <;> simp
        dsimp only
        simp only [eq _ ne]
      · rfl
    · rfl
  unfold Cursor.next
  split <;> split <;> grind

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

theorem ReadTree.untried (tree : ReadTree A B cfg) (ξ η : Flags n) (W : Flags n)
    (i : Fin n) (eq : ∀ j, j ≠ i → (j ∈ ξ ↔ j ∈ η)) (t : ℕ)
    (hi : i ∈ ((tree.flow ξ).follow W t).free) :
    (tree.flow η).follow W t = (tree.flow ξ).follow W t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Flow.follow] at hi
    rw [Flow.follow,Flow.follow,ih (freshEarlier _ _ _ _ hi).1]
    exact untriedNext _ _ _ _ _ eq hi

theorem ReadTree.unchanged (tree : ReadTree A B cfg) (ξ W : Flags n) (i : Fin n) (t : ℕ) :
    offered L cfg ((tree.flow (insert i ξ)).follow W t) i =
      offered L cfg ((tree.flow ξ).follow W t) i := by
  by_cases a : i ∈ ((tree.flow ξ).follow W t).free
  · rw [tree.untried ξ (insert i ξ) W i (fun j hj => by simp [hj]) t a]
  by_cases b : i ∈ ((tree.flow (insert i ξ)).follow W t).free
  · rw [tree.untried (insert i ξ) ξ W i (fun j hj => by simp [hj]) t b]
  rw [offerFree _ _ _ _ a,offerFree _ _ _ _ b]
