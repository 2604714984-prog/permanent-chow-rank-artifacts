module

public import PermExit1P2.Repin
public import PermExit1P2.TreeScale

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

structure TreeConfig (n : ℕ) where
  span : SpanChoice
  opening : ℕ
  rates : RaisedRates
  horizon : opening + trialLimit n < n
  order : 1/3 < span.rate ∧ span.rate < 1/2 ∧ 0 < rates.ρ ∧
    span.rate+(1-span.rate)*rates.ρ < rates.rate ∧ rates.rate < 1/2

def TreeScale.config {src : P2NumericInterface} {e : EndPlan src} (t : TreeScale n e) :
    TreeConfig n :=
  ⟨e.span,t.opening.data.T,t.rates,by have := t.time.1;omega,
    e.order.2.1,e.order.2.2.1,t.order.2.2.2.2.1,t.order.2.2.1,t.order.2.2.2.1⟩

def wordProject (K : Type u) [Field K] (s : ℕ) (i : Fin n) :
    Layer K n s →ₗ[K] Layer K n s where
  toFun f S := if i ∈ S.val then f S else 0
  map_add' f g := by funext S; by_cases h : i ∈ S.val <;> simp [h]
  map_smul' a f := by funext S; by_cases h : i ∈ S.val <;> simp [h]

/-- 保留已回答位的标号，故不必在相邻层之间另选置换。 -/
def piece {s} (V : Space K n s) (i : Fin n) (yes : Bool) : Space K n s :=
  if yes then V.map (wordProject K s i) else V ⊓ LinearMap.ker (wordProject K s i)

omit [CharZero K] in
theorem pieceSplit {s} (V : Space K n s) (i : Fin n) :
    dim (piece V i true) + dim (piece V i false) = dim V :=
  rankOfMap (wordProject K s i) V

def powerPiece (A : LocalInput I L n2) (B : StrictMax A) : ∀ j, Space K n (A.s+j)
  | 0 => B.Y.Y
  | j+1 => map₂ (I.mul 1 (A.s+j)) A.X (powerPiece A B j)

def forcedMean (L : Parent K n) (R : Finset (Fin n)) (ρ : ℝ) :=
  ∑ S : Finset (Fin n), bernWeight ρ S * nullity L (R ∪ S)

inductive Phase where
  | live | read | skip | justStopped | stop

structure Cursor (K : Type u) [Field K] (n s : ℕ) where
  clock : ℕ
  R : Finset (Fin n)
  hits : Finset (Fin n)
  skips : Finset (Fin n)
  disjoint : Disjoint R skips
  subset : hits ⊆ R
  pieces : ∀ j, Space K n (s+j)
  phase : Phase

variable {s : ℕ}

def Cursor.free (v : Cursor K n s) := (v.R ∪ v.skips)ᶜ
def Cursor.m (v : Cursor K n s) := n-v.R.card
def Cursor.occupation (v : Cursor K n s) := s-v.hits.card

omit [CharZero K] in
theorem Cursor.remaining (v : Cursor K n s) : v.m+v.R.card=n :=
  Nat.sub_add_cancel (by simpa using card_le_univ v.R)

def Cursor.delta (v : Cursor K n s) (i : Fin n) (j : ℕ) :=
  dim (piece (v.pieces j) i true)/Nat.choose (v.m-1) (v.occupation+j-1) -
  dim (piece (v.pieces j) i false)/Nat.choose (v.m-1) (v.occupation+j)

def Cursor.winners (v : Cursor K n s) : Finset (Fin n) := by
  classical
  exact v.free.filter (fun i => ∀ j ∈ v.free, v.delta j 0 ≤ v.delta i 0)

omit [CharZero K] in
theorem Cursor.hasWinner (v : Cursor K n s) (h : v.free.Nonempty) : v.winners.Nonempty := by
  obtain ⟨i,hi,hm⟩ := v.free.exists_max_image (fun i => v.delta i 0) h
  exact ⟨i,mem_filter.mpr ⟨hi,hm⟩⟩

def Cursor.choose (v : Cursor K n s) (h : v.free.Nonempty) :=
  v.winners.min' (v.hasWinner h)

omit [CharZero K] in
theorem Cursor.strategy (v : Cursor K n s) (h : v.free.Nonempty) :
    v.choose h ∈ v.free ∧ (∀ j ∈ v.free, v.delta j 0 ≤ v.delta (v.choose h) 0) ∧
    ∀ j ∈ v.winners, v.choose h ≤ j := by
  obtain ⟨a,b⟩ := mem_filter.mp (v.winners.min'_mem (v.hasWinner h))
  exact ⟨a,b,fun j hj => min'_le _ j hj⟩

abbrev Flags (n : ℕ) := Finset (Fin n)
abbrev Sample (n s : ℕ) := Flags n × Word n s

def sampleMass (cfg : TreeConfig n) (ω : Sample n s) :=
  bernWeight cfg.span.rate ω.1 / n.choose s

def Cursor.frozen (v : Cursor K n s) : Cursor K n s :=
  { v with clock := v.clock+1, phase := .stop }

def Cursor.skip (v : Cursor K n s) (i : Fin n) (hi : i ∈ v.free) : Cursor K n s :=
  { v with clock := v.clock+1, skips := insert i v.skips, phase := .skip
           disjoint := disjoint_insert_right.mpr
             ⟨fun h => mem_compl.mp hi (mem_union_left _ h),v.disjoint⟩ }

def Cursor.read (v : Cursor K n s) (i : Fin n) (hi : i ∈ v.free) (a : Bool)
    (L : Parent K n) (cfg : TreeConfig n) : Cursor K n s :=
  { clock := v.clock+1, R := insert i v.R, hits := if a then insert i v.hits else v.hits
    skips := v.skips
    disjoint := disjoint_insert_left.mpr
      ⟨fun h => mem_compl.mp hi (mem_union_right _ h),v.disjoint⟩
    subset := by
      split
      · exact insert_subset (mem_insert_self _ _) (v.subset.trans (subset_insert _ _))
      · exact v.subset.trans (subset_insert _ _)
    pieces := fun j => piece (v.pieces j) i a
    phase := if cfg.rates.stop < forcedMean L (insert i v.R) cfg.rates.ρ then
      .justStopped else .read }

inductive Action (n : ℕ) where
  | read (i : Fin n)
  | skip (i : Fin n)
  | stop

def Cursor.decideAction (v : Cursor K n s) (L : Parent K n) (cfg : TreeConfig n)
    (ξ : Flags n) : Action n :=
  if v.clock < cfg.opening + trialLimit n ∧ forcedMean L v.R cfg.rates.ρ ≤ cfg.rates.stop then
    if h : v.free.Nonempty then
      let i := v.choose h
      if v.clock < cfg.opening ∨ i ∈ ξ then .read i else .skip i
    else .stop
  else .stop

omit [CharZero K] in
theorem Cursor.fresh (v : Cursor K n s) (L : Parent K n) (cfg : TreeConfig n)
    (ξ : Flags n) {i} (h : v.decideAction L cfg ξ = .read i ∨ v.decideAction L cfg ξ = .skip i) :
    i ∈ v.free := by
  unfold decideAction at h
  split at h
  · split at h
    next h' =>
      dsimp only at h
      split at h <;> simp at h <;> subst i <;> exact (v.strategy h').1
    next => simp at h
  · simp at h

def Cursor.next (v : Cursor K n s) (L : Parent K n) (cfg : TreeConfig n)
    (ξ : Flags n) (answer : Fin n → Bool) : Cursor K n s :=
  match h : v.decideAction L cfg ξ with
  | .stop => v.frozen
  | .skip i => v.skip i (v.fresh L cfg ξ (Or.inr h))
  | .read i => v.read i (v.fresh L cfg ξ (Or.inl h)) (answer i) L cfg

structure ReadTree (A : LocalInput I L n2) (B : StrictMax A) (cfg : TreeConfig n) : Type u where
  initial : ∀ j, Space K n (A.s+j)
  start : initial = powerPiece A B

variable {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}

def ReadTree.canonical (A : LocalInput I L n2) (B : StrictMax A) (cfg : TreeConfig n) :
    ReadTree A B cfg := ⟨powerPiece A B,rfl⟩

def ReadTree.root (tree : ReadTree A B cfg) : Cursor K n A.s :=
  ⟨0,∅,∅,∅,by simp,by simp,tree.initial,
    if cfg.rates.stop < forcedMean L ∅ cfg.rates.ρ then .justStopped else .live⟩

def ReadTree.run (tree : ReadTree A B cfg) (ω : Sample n A.s) : ℕ → Cursor K n A.s
  | 0 => tree.root
  | t+1 => (tree.run ω t).next L cfg ω.1 (fun i => decide (i ∈ ω.2.val))

theorem ReadTree.invariants (tree : ReadTree A B cfg) (ω : Sample n A.s) (t : ℕ) :
    let v := tree.run ω t
    v.clock=t ∧ v.R.card+v.skips.card ≤ t ∧ v.hits ⊆ ω.2.val := by
  induction t with
  | zero => simp [run,root]
  | succ t ih =>
    rw [run]
    generalize tree.run ω t = v at ih ⊢
    obtain ⟨hc,hs,ha⟩ := ih
    unfold Cursor.next
    split
    · exact ⟨congrArg Nat.succ hc,by simp only [Cursor.frozen];omega, ha⟩
    · next i _ =>
        exact ⟨congrArg Nat.succ hc,by simp only [Cursor.skip];have := card_insert_le i v.skips;omega,ha⟩
    · next i _ =>
        refine ⟨congrArg Nat.succ hc, ?_, ?_⟩
        · simp only [Cursor.read];have := card_insert_le i v.R;omega
        · simp only [Cursor.read,decide_eq_true_eq]
          split
          next h => exact insert_subset h ha
          next => exact ha

theorem ReadTree.legal (tree : ReadTree A B cfg) (ω : Sample n A.s) (t : ℕ)
    (ht : t < cfg.opening + trialLimit n) :
    let v := tree.run ω t
    v.occupation+v.hits.card=A.s ∧ v.m+v.R.card=n ∧ v.free.Nonempty := by
  obtain ⟨_,hs,ha⟩ := tree.invariants ω t
  let v := tree.run ω t
  have hh : v.hits.card ≤ A.s := (card_le_card ha).trans_eq ω.2.property
  refine ⟨Nat.sub_add_cancel hh, v.remaining, ?_⟩
  have h : (v.R ∪ v.skips).card < (univ : Finset (Fin n)).card := by
    rw [card_union_of_disjoint v.disjoint,card_univ,Fintype.card_fin]
    exact hs.trans_lt (ht.trans cfg.horizon)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card h
  exact ⟨i,mem_compl.mpr hi⟩
