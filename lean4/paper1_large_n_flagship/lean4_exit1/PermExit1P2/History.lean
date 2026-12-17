module

public import PermExit1P2.Assembly

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

variable {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}

def sameReply {s : ℕ} (cfg : TreeConfig n) (t : ℕ) (ω η : Sample n s) : Action n → Prop
  | .stop => True
  | .skip i => i ∉ η.1
  | .read i => (t < cfg.opening ∨ i ∈ η.1) ∧ (i ∈ η.2.val ↔ i ∈ ω.2.val)

omit [CharZero K] in
theorem replyStep {s : ℕ} (v : Cursor K n s) (cfg : TreeConfig n) (L : Parent K n)
    (ω η : Sample n s)
    (h : match v.decideAction L cfg ω.1 with
      | .stop => True
      | .skip i => i ∉ η.1
      | .read i => (v.clock < cfg.opening ∨ i ∈ η.1) ∧ (i ∈ η.2.val ↔ i ∈ ω.2.val)) :
    v.next L cfg η.1 (fun i => decide (i ∈ η.2.val)) =
      v.next L cfg ω.1 (fun i => decide (i ∈ ω.2.val)) := by
  have eq : v.decideAction L cfg η.1 = v.decideAction L cfg ω.1 := by
    unfold Cursor.decideAction at h ⊢
    split
    · rename_i hw
      split
      next hg =>
        by_cases hp : v.clock < cfg.opening ∨ v.choose hg ∈ ω.1
        · simp only [hw,hg,hp,ite_true,dite_true] at h
          rw [ite_eq_left hp,ite_eq_left h.1]
        · simp only [hw,hg,hp,dite_true,ite_false] at h
          rw [ite_eq_right hp,ite_eq_right (not_or.mpr ⟨(not_or.mp hp).1,h⟩)]
      next => rfl
    · rfl
  unfold Cursor.next
  split <;> split <;> grind


namespace ReadTree
variable (tree : ReadTree A B cfg) (ω η : Sample n A.s)

def probe (t : ℕ) := (tree.run ω t).decideAction L cfg ω.1

def agrees (t : ℕ) := ∀ j < t, sameReply cfg j ω η (tree.probe ω j)

theorem replay {t} (h : tree.agrees ω η t) : tree.run η t = tree.run ω t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih (fun j hj => h j (by omega))]
    apply replyStep
    rw [(tree.invariants ω t).1]
    have g := h t (by omega)
    unfold probe sameReply at g
    split at g <;> exact g

def flagsRead : ℕ → Flags n
  | 0 => ∅
  | t+1 => match tree.probe ω t with
    | .read i => if t < cfg.opening then flagsRead t else insert i (flagsRead t)
    | _ => flagsRead t

theorem flagSubset (t : ℕ) : tree.flagsRead ω t ⊆ (tree.run ω t).R := by
  induction t with
  | zero => simp [flagsRead]
  | succ t ih =>
    rw [flagsRead,run]
    unfold probe Cursor.next
    split
    · next i ha =>
        split <;> split <;> try grind
        all_goals
          rename_i j hj
          have he : i = j := by grind
          subst j
          first
          | exact ih.trans (subset_insert _ _)
          | exact insert_subset (mem_insert_self _ _) (ih.trans (subset_insert _ _))
    · split <;> first | exact ih | grind

def record (t : ℕ) : Cylinder n A.s :=
  let v := tree.run ω t
  ⟨tree.flagsRead ω t,v.skips,v.R,v.hits,
   v.disjoint.mono_left (tree.flagSubset ω t),v.subset,
   (card_le_card (tree.invariants ω t).2.2).trans_eq ω.2.property⟩

theorem hitUpdate {R P W V : Finset (Fin n)} {i : Fin n} (hi : i ∉ R) (hp : P ⊆ R) :
    W ∩ insert i R = (if decide (i ∈ V) then insert i P else P) ↔
    W ∩ R = P ∧ (i ∈ W ↔ i ∈ V) := by
  have hn : i ∉ P := fun h => hi (hp h)
  constructor
  · intro h
    constructor
    · ext j
      by_cases hj : j = i
      · subst j; simp [hi,hn]
      · have g := congrArg (fun S : Finset (Fin n) => j ∈ S) h
        split at g <;> simpa [hj] using g
    · have g := congrArg (fun S : Finset (Fin n) => i ∈ S) h
      by_cases a : i ∈ V <;> simpa [a,hn] using g
  · rintro ⟨rfl,h⟩
    ext j
    by_cases a : i ∈ V <;> by_cases b : j = i <;> simp [b,a,h,hi]

set_option maxHeartbeats 500000 in
theorem agrees_iff (t : ℕ) :
    tree.agrees ω η t ↔ (tree.record ω t).matchesSample η.1 η.2.val := by
  induction t with
  | zero => simp [agrees,record,flagsRead,run,root,Cylinder.matchesSample,η.2.property]
  | succ t ih =>
    have eq : tree.agrees ω η (t+1) ↔ tree.agrees ω η t ∧
        sameReply cfg t ω η (tree.probe ω t) := by
      unfold agrees
      exact ⟨fun h => ⟨fun j hj => h j (by omega), h t (by omega)⟩,
        fun ⟨h,g⟩ j hj => if e : j=t then e.symm ▸ g else h j (by omega)⟩
    rw [eq,ih]
    simp only [record,Cylinder.matchesSample,η.2.property,and_true]
    rw [flagsRead,run]
    unfold probe Cursor.next
    split
    · next i ha =>
      have hi := (tree.run ω t).fresh L cfg ω.1 (Or.inl ha)
      have hn : i ∉ (tree.run ω t).R := fun h => mem_compl.mp hi (mem_union_left _ h)
      split <;> split <;> try grind
      all_goals
        rename_i j hj
        have he : i = j := by grind
        subst j
        simp only [ha,sameReply,Cursor.read,hitUpdate hn (tree.run ω t).subset,insert_subset_iff]
        tauto
    · split
      · next ha => simp [ha,Cursor.frozen,sameReply]
      · next i ha => simp only [ha,Cursor.skip,sameReply,disjoint_insert_right];tauto
      · grind

end ReadTree
