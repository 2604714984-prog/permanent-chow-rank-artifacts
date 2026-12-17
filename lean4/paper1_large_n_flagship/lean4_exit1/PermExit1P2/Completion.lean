module

public import PermExit1P2.EveryTable
public import PermExit1P2.Tails

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

theorem urnPositive (k h r : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ urn k h r f := by
  induction k generalizing h r f with
  | zero => exact hf _
  | succ k ih =>
    cases h with
    | zero => exact hf _
    | succ h =>
      cases r with
      | zero => exact hf _
      | succ r =>
        rw [urn]
        have g : ((h:ℝ)+1)/(h+r+2:ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        exact add_nonneg (mul_nonneg (by positivity) (ih _ _ _ fun i => hf _))
          (mul_nonneg (sub_nonneg.mpr g) (ih _ _ _ hf))

theorem hyperStep {m u : ℕ} (hu : 0 < u) (hm : u < m) (k : ℕ) (f : ℕ → ℝ) :
    hyperMean m u (k+1) f = mixMean ((u:ℝ)/m)
      (hyperMean (m-1) (u-1) k (fun j => f (j+1))) (hyperMean (m-1) u k f) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show v+2 ≤ m from hm)
  subst m
  unfold hyperMean mixMean
  rw [show v+2+d-(v+1)=d+1 by omega, show v+2+d-1-(v+1-1)=d+1 by omega,
    show v+2+d-1-(v+1)=d by omega, Nat.succ_sub_one,urn]
  push_cast
  ring

theorem fixedRestrict {n : ℕ} (S J : Finset (Fin n)) (sub : J ⊆ S)
    (k : ℕ) (lo : J.card ≤ k) (hi : k+J.card ≤ S.card) (f : ℕ → ℝ) :
    fixedMean S (fun W => f (W ∩ J).card) k = hyperMean S.card k J.card f := by
  induction J using Finset.induction_on generalizing S k f with
  | empty =>
    have he : (S.card.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : k ≤ S.card)).ne'
    simp [fixedMean,hyperMean,urn,card_powersetCard,he]
  | @insert i J hj ih =>
    obtain ⟨a,d⟩ := insert_subset_iff.mp sub
    rw [card_insert_of_notMem hj] at lo hi ⊢
    have e := subset_erase.mpr ⟨d,hj⟩
    have g := card_erase_of_mem a
    rw [splitUniform S _ i a k (by omega) (by omega),hyperStep (by omega) (by omega),
      ← g, ← ih _ e (k-1) (by omega) (by omega) _,← ih _ e k (by omega) (by omega) _]
    apply congrArg₂ (mixMean _)
    · apply fixedCongr
      intro T _
      rw [← insert_inter_distrib,card_insert_of_notMem (by simp [hj])]
    · apply fixedCongr
      intro T h
      have h' : i ∉ T := (subset_erase.mp h).2
      rw [inter_insert_of_notMem h']

universe u
variable {K : Type u} [Field K] {n s : ℕ}

/-- 固定目标读长 k。到达 k 后若继续读则清零，提前冻结则保留余位补读的条件期望。 -/
def fillValue (k : ℕ) (f : ℕ → ℝ) (v : Cursor K n s) :=
  if v.R.card ≤ k then
    hyperMean v.m v.occupation (k-v.R.card) (fun j => f (v.hits.card+j))
  else 0

theorem fillNonneg (k : ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (v : Cursor K n s) :
    0 ≤ fillValue k f v := by
  unfold fillValue
  split
  · exact urnPositive _ _ _ _ (fun _ => hf _)
  · exact le_rfl

namespace Flow
variable {w : Flow K n s} {b T : ℕ}

theorem valid.fillStep (h : w.valid b T) (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {t : ℕ} (ht : t < T) (v) (hv : w.reached t v) :
    w.transition (fillValue k f) v ≤ fillValue k f v := by
  unfold transition child Cursor.next
  split
  · next ha => simp [θ,act,ha,mixMean,fillValue,Cursor.frozen,Cursor.occupation,Cursor.m]; exact le_rfl
  · next i ha => simp [θ,act,ha,mixMean,fillValue,Cursor.skip,Cursor.occupation,Cursor.m]; exact le_rfl
  · next i ha =>
      have g := h t ht v hv i ha
      have hi := v.fresh w.L w.cfg w.table (Or.inl ha)
      have hn : i ∉ v.R := fun e => mem_compl.mp hi (mem_union_left _ e)
      have hh : i ∉ v.hits := fun e => hn (v.subset e)
      simp only [θ,act,ha]
      by_cases he : v.R.card < k
      · have a := g.upper
        have d := hyperStep g.lower (show v.occupation < v.m by omega) (k-(v.R.card+1))
          (fun j => f (v.hits.card+j))
        rw [show k-(v.R.card+1)+1=k-v.R.card by omega] at d
        simp only [fillValue,Cursor.read,ite_true,Bool.false_eq_true,ite_false, Cursor.m,
          Cursor.occupation,card_insert_of_notMem hn,card_insert_of_notMem hh, he.le,
          show v.R.card+1 ≤ k from he, Nat.sub_sub, Nat.add_right_comm v.hits.card 1] at d ⊢
        simpa only [Nat.add_assoc, Nat.add_comm 1] using d.ge
      · apply le_trans _ (fillNonneg k f hf v)
        simp [fillValue,Cursor.read,card_insert_of_notMem hn,show ¬v.R.card+1 ≤ k by omega,mixMean]

theorem valid.fillBound (h : w.valid b T) (k : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i)
    {t : ℕ} (ht : t ≤ T) : w.mean t (fillValue k f) ≤ fillValue k f w.root := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [mean]
    exact (h.mono (by omega) _ _ (h.fillStep k f hf ht)).trans (ih (by omega))

end Flow
