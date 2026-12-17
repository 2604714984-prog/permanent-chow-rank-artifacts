module

public import PermExit1P2.Reveal

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

def flagAvg (p : ℝ) (f : Flags n → ℝ) := ∑ ξ, bernWeight p ξ*f ξ

theorem flagSum {α : Type} (p : ℝ) (S : Finset α) (f : α → Flags n → ℝ) :
    flagAvg p (fun ξ => ∑ i ∈ S, f i ξ) = ∑ i ∈ S, flagAvg p (f i) := by
  unfold flagAvg
  simp only [mul_sum]
  rw [sum_comm]

theorem flagSplit (p : ℝ) (hp : 0 < p) (i : Fin n) (f : Flags n → ℝ)
    (h : ∀ ξ, f (insert i ξ)=f ξ) :
    flagAvg p (fun ξ => if i ∈ ξ then 0 else f ξ) =
    (1-p)/p*flagAvg p (fun ξ => if i ∈ ξ then f ξ else 0) := by
  obtain ⟨a,b⟩ := conditionalBernoulli (notMem_erase i univ) p f (fun T _ => h T)
  rw [insert_erase (mem_univ i)] at a b
  have e : ∀ g : Flags n → ℝ, bernOver univ p g = flagAvg p g := fun g => by
    simp [bernOver,flagAvg,bernWeight]
  rw [← e,← e,a,b]
  field_simp

theorem fixedSum {α : Type} (s : ℕ) (D : Finset α) (f : α → Flags n → ℝ) :
    fixedMean univ (fun W => ∑ i ∈ D, f i W) s = ∑ i ∈ D, fixedMean univ (f i) s := by
  unfold fixedMean
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem Flow.clockFollow {s : ℕ} (w : Flow K n s) (W : Flags n) (t : ℕ) :
    (w.follow W t).clock = w.root.clock+t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [follow]
    unfold Cursor.next
    split <;> exact congrArg Nat.succ ih

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

namespace ReadTree
variable (tree : ReadTree A B r.config)

def fee (k : ℕ) (ξ : Flags n) (f : Flow K n A.s → Cursor K n A.s → ℝ) :=
  fixedMean univ (fun W => f (tree.flow ξ) ((tree.flow ξ).follow W k)) A.s

def readAt (t : ℕ) (ξ : Flags n) := tree.fee (r.opening.data.T+t) ξ Flow.pay
def skipAt (t : ℕ) (ξ : Flags n) := tree.fee (r.opening.data.T+t) ξ skipFee
def readTotal (t : ℕ) (ξ : Flags n) := ∑ j ∈ range t, tree.readAt j ξ
def skipTotal (t : ℕ) (ξ : Flags n) := ∑ j ∈ range t, tree.skipAt j ξ
def nextFee (t : ℕ) (ξ : Flags n) := tree.readAt t ξ + tree.skipAt t ξ

theorem chargeSplit (t : ℕ) :
    flagAvg e.span.rate (tree.skipAt t) =
      (1-e.span.rate)/e.span.rate*flagAvg e.span.rate (tree.readAt t) := by
  let k := r.opening.data.T+t
  let f := fun (i : Fin n) (ξ W : Flags n) => offered L r.config ((tree.flow ξ).follow W k) i
  let g := fun i ξ => fixedMean univ (f i ξ) A.s
  have h := fun ξ W => offerSplit (tree.flow ξ) ((tree.flow ξ).follow W k)
    (by rw [Flow.clockFollow];change r.opening.data.T ≤ 0+(r.opening.data.T+t);omega)
  have a : tree.readAt t = fun ξ => ∑ i, if i ∈ ξ then g i ξ else 0 := by
    funext ξ
    have u : (fun W => (tree.flow ξ).pay ((tree.flow ξ).follow W k)) =
        fun W => ∑ i, if i ∈ ξ then f i ξ W else 0 := funext fun W => (h ξ W).1
    change fixedMean univ _ _ = _
    rw [u,fixedSum A.s univ (fun i W => if i ∈ ξ then f i ξ W else 0)]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ ξ <;> simp [hi,g,fixedMean]
  have b : tree.skipAt t = fun ξ => ∑ i, if i ∈ ξ then 0 else g i ξ := by
    funext ξ
    have u : (fun W => skipFee (tree.flow ξ) ((tree.flow ξ).follow W k)) =
        fun W => ∑ i, if i ∈ ξ then 0 else f i ξ W := funext fun W => (h ξ W).2
    change fixedMean univ _ _ = _
    rw [u,fixedSum A.s univ (fun i W => if i ∈ ξ then 0 else f i ξ W)]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ ξ <;> simp [hi,g,fixedMean]
  rw [a,b,flagSum _ _ (fun i ξ => if i ∈ ξ then 0 else g i ξ),
    flagSum _ _ (fun i ξ => if i ∈ ξ then g i ξ else 0),mul_sum]
  refine sum_congr rfl fun i _ => flagSplit _ (by linarith [e.order.2.1]) i (g i) ?_
  intro ξ
  exact fixedCongr (fun W _ => tree.unchanged ξ W i k)

theorem totalCoupling (t : ℕ) :
    flagAvg e.span.rate (tree.skipTotal t) =
      (1-e.span.rate)/e.span.rate*flagAvg e.span.rate (tree.readTotal t) := by
  unfold skipTotal readTotal
  rw [flagSum _ _ tree.skipAt,flagSum _ _ tree.readAt,mul_sum]
  exact sum_congr rfl fun i _ => tree.chargeSplit i

theorem feeNonneg (ξ : Flags n) (k : ℕ) :
    0 ≤ tree.fee k ξ Flow.pay ∧ 0 ≤ tree.fee k ξ skipFee := by
  constructor <;> apply div_nonneg _ (by positivity) <;> apply sum_nonneg <;> intro W _
  · unfold Flow.pay
    split <;> simp
  · unfold skipFee
    split <;> simp [stake]

theorem readBudget (caps : TableLaw tree r.threeFine) (ξ : Flags n) (t : ℕ)
    (ht : t ≤ trialLimit n) : tree.readTotal t ξ ≤ e.base.caps.read := by
  have h := (caps ξ (r.opening.data.T+t) (Nat.add_le_add_left ht _)).2.2
  change ∑ i ∈ range (r.opening.data.T+t), tree.fee i ξ Flow.pay ≤ _ at h
  rw [sum_range_add] at h
  exact (le_add_of_nonneg_left (sum_nonneg fun i _ => (tree.feeNonneg ξ i).1)).trans h

end ReadTree
