module

public import PermExit1P2.ReadUrn

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

variable {T t : ℕ} {w : Flow K n s} {v : Cursor K n s}

theorem decrement (valid : w.valid 3 T) (ht : t < T) (hv : w.reached t v)
    (k : ℕ) (x : ℝ) : w.transition (rest k x) v ≤ rest k x v := by
  unfold Flow.transition Flow.θ Flow.child
  cases h : w.act v with
  | stop =>
    have u : v.decideAction w.L w.cfg w.table = .stop := h
    have z (a : Bool) : v.next w.L w.cfg w.table (fun _ => a) = v.frozen := by
      unfold Cursor.next
      split <;> grind
    simp only [z,mixMean,zero_mul,sub_zero,one_mul,zero_add]
    exact le_rfl
  | skip i =>
    have hf := v.fresh w.L w.cfg w.table (Or.inr h)
    rw [nextSkip _ _ _ _ _ hf h,nextSkip _ _ _ _ _ hf h]
    simp only [mixMean,zero_mul,sub_zero,one_mul,zero_add]
    exact le_rfl
  | read i =>
    have hf := v.fresh w.L w.cfg w.table (Or.inl h)
    rw [nextRead _ _ _ _ _ hf h,nextRead _ _ _ _ _ hf h]
    by_cases ok : v.R.card < k
    · have a := valid _ ht _ hv i h
      exact (draw k x v a.lower (by have := a.upper;omega) ok i hf _ _).le
    have y : i ∉ v.R := fun p => mem_compl.mp hf (mem_union_left _ p)
    have z (b) : rest k x (v.read i hf b w.L w.cfg) = 0 := by
      have g : (v.read i hf b w.L w.cfg).R.card=v.R.card+1 := card_insert_of_notMem y
      exact ite_eq_right (by omega)
    rw [z,z]
    simpa only [mixMean,mul_zero,add_zero] using restNonneg k x v

theorem accumulated (valid : w.valid 3 T) (ht : t ≤ T) (k : ℕ) (x : ℝ) :
    w.mean t (rest k x) ≤ rest k x w.root := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Flow.mean]
    exact (valid.mono (by omega : t ≤ T) _ _
      (fun _ hv => decrement valid ht hv _ _)).trans (ih (by omega))

theorem dominate (v : Cursor K n s) (x : ℝ) (hx : 0 < x) (ht : v.R.card ≤ T) :
    bad n s v.R.card x v.hits.card ≤ ∑ j ∈ range T, rest (j+1) x v := by
  by_cases g : v.R.card = 0
  · have a : v.hits.card = 0 := by have := card_le_card v.subset;omega
    simp only [g,a,bad,Nat.cast_zero,zero_mul,zero_div,sub_zero,abs_zero,ite_eq_right hx.not_ge]
    exact sum_nonneg fun _ _ => restNonneg _ _ _
  have u := single_le_sum (f:=fun j => rest (j+1) x v) (s:=range T)
    (fun j _ => restNonneg _ _ _) (mem_range.mpr (by omega : v.R.card-1 < T))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ v.R.card)] at u
  simpa only [rest,le_refl,ite_true,Nat.sub_self,urn,Nat.zero_add] using u
