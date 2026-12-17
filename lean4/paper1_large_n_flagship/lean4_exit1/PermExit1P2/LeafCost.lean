module

public import PermExit1P2.Restore

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ}

theorem Flow.followReached (w : Flow K n s) (W : Flags n) (t : ℕ) :
    w.reached t (w.follow W t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let v := w.follow W t
    rw [follow]
    have g : ∃ b, v.next w.L w.cfg w.table (fun i => decide (i ∈ W)) = w.child v b := by
      unfold child Cursor.next
      split
      · exact ⟨true,rfl⟩
      · exact ⟨true,rfl⟩
      · next i _ => exact ⟨decide (i ∈ W),rfl⟩
    obtain ⟨b,h⟩ := g
    exact ⟨v,b,ih,h⟩

theorem Cursor.leafSplit (v : Cursor K n s) (H : Flags n) (hr : H ⊆ v.Rᶜ)
    (hf : v.free.Nonempty) :
    ∑ j ∈ H, stake v j ≤ (∑ j ∈ v.skips, stake v j)+H.card*stake v (v.choose hf) := by
  rw [← sum_filter_add_sum_filter_not H (· ∈ v.skips)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · exact fun j hj => (mem_filter.mp hj).2
    · exact fun _ _ _ => le_max_right _ _
  · let U := H.filter (· ∉ v.skips)
    have h : ∀ j ∈ U, stake v j ≤ stake v (v.choose hf) := by
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      have f : j ∈ v.free := mem_compl.mpr (by simp [mem_compl.mp (hr a),b])
      exact max_le_max ((v.strategy hf).2.1 j f) le_rfl
    apply (sum_le_sum h).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (filter_subset _ H))
      (le_max_right _ _)

theorem Flow.nextStake (w : Flow K n s) (v : Cursor K n s) (hf : v.free.Nonempty)
    (hl : forcedMean w.L v.R w.cfg.rates.ρ ≤ w.cfg.rates.stop)
    (ht : v.clock < w.cfg.opening+trialLimit n) :
    stake v (v.choose hf) = w.pay v + skipFee w v := by
  unfold pay skipFee act Cursor.decideAction
  simp only [ht,hl,and_self,ite_true,hf,dite_true]
  by_cases a : v.clock < w.cfg.opening ∨ v.choose hf ∈ w.table <;> simp [a,stake]

def leafCap (w : Flow K n s) (C : ℝ) (T : ℕ) (v : Cursor K n s) :=
  (1+mesh n)*(v.bag+3*T*(|v.gap 3|+10/n))+C*T*(w.pay v+skipFee w v)

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

theorem ReadTree.leafCost (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (laws : P2SliceInterface A) {ξ : Flags n} (good : Good q.tree L tree.openSites ξ)
    {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    {v} (hv : (tree.flow ξ).reached (q.tree.opening.data.T+t) v) (C : ℝ)
    (H : Flags n) (hr : H ⊆ v.Rᶜ) (size : (H.card:ℝ) ≤ C*(↑(q.tree.opening.data.T+t:ℕ):ℝ)) :
    ∑ j ∈ H, stake v j ≤ leafCap (tree.flow ξ) C (q.tree.opening.data.T+t) v := by
  let T := q.tree.opening.data.T+t
  have h : T < q.tree.T := Nat.add_lt_add_left (mem_Ico.mp ht).2 _
  obtain ⟨clock,ct,hf⟩ := tree.timeInfo hv h
  have live := (tree.goodLive good hv h.le).2
  have band := tree.allBands laws good hv h
  have g := band (v.choose hf) (fun a => mem_compl.mp (v.strategy hf).1 (mem_union_left _ a))
  have b := g.step.coeff 0 (by decide)
  simp only [Nat.cast_zero,add_zero,sub_zero] at b
  have a : 1 ≤ (1+mesh n)*v.coeff := by
    have c := card_le_card v.subset
    have d := v.remaining
    apply meshFactor (m:=v.m) (u:=v.occupation) A.valid.2 (by omega) (shortTime q ht).2
      g.remaining (by omega) (by omega) (Nat.sub_le _ _) _ b.1 b.2
    unfold Cursor.occupation
    omega
  have e := v.restore ⟨g.lower,by have := g.upper;omega⟩ a band
  have hi : v.clock < q.tree.config.opening + trialLimit n := clock ▸ h
  have x := (tree.flow ξ).nextStake v hf live hi
  unfold leafCap
  rw [← x]
  apply (v.leafSplit H hr hf).trans
  refine add_le_add (e.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_)
    (by linarith [meshPositive n]))) (mul_le_mul_of_nonneg_right size (le_max_right _ _))
  have p : v.shifted 3 ≤ |v.gap 3|+10/n := by
    unfold Cursor.shifted
    norm_num
    exact le_abs_self _
  calc
    _ ≤ (v.skips.card:ℝ)*(3*(|v.gap 3|+10/n)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p (by norm_num)) (by positivity)
    _ ≤ (T:ℝ)*(3*(|v.gap 3|+10/n)) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show v.skips.card ≤ T by unfold T;omega)) (by positivity)
    _ = _ := by unfold T;ring
