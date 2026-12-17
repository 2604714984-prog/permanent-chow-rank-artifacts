module

public import PermExit1.F3
public import PermExit1P3.Mark
public import PermExit1P3C

@[expose] public section
noncomputable section
namespace Perm86.Merge
open Finset PermExit1P3C
universe u v
variable {K : Type u} [Field K] [CharZero K] {n p : ℕ}
    {ι : Type v} [Fintype ι] [DecidableEq ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    {a : EvalFamily K n ι L n2} {o : IndexOrder ι} {h : p ≤ n}
    (S : ActualPartition K n ι L n2 a o p h)

def order (o : IndexOrder ι) : PermExit1.IndexOrder ι := ⟨o.m, o.enum⟩

theorem samePrefix (o : IndexOrder ι) (i : ι) :
    (order o).before (o.enum.symm i) = o.beforeEl i := by
  ext x
  rw [IndexOrder.mem_beforeEl_iff]
  change x ∈ (Finset.univ.filter (fun t : Fin o.m => t < o.enum.symm i)).image o.enum ↔ _
  simp only [Finset.mem_image,Finset.mem_filter]
  exact ⟨by rintro ⟨t,ht,rfl⟩; rw [Equiv.symm_apply_apply]; exact ht.2,
    fun h => ⟨o.enum.symm x,⟨mem_univ _,h⟩,o.enum.apply_symm_apply x⟩⟩

def cuts : PermExit1.F3.Cuts ι := ⟨S.D1,S.high,S.low⟩

theorem cuts_spec :
    (cuts S).early = S.D1 ∧ (cuts S).high ∪ (cuts S).low = S.H ∧
    ∀ i ∈ S.H, i ∈ (cuts S).high ↔ Cbin n p <
      2 * vInc a ((order o).before (o.enum.symm i)) i p h := by
  simp only [samePrefix]
  exact ⟨rfl,S.split_union,S.high_def⟩

def vv (i : ι) := vInc a (o.beforeEl i) i p h
def bb (i : ι) := bInc a (o.beforeEl i) i p h

/-- Summing actual increments over an arbitrary subfamily is bounded by
the missing rank before the whole block. No permutation of the block. -/
theorem prefixBound :
    (∑ i ∈ S.high, ((vv (a:=a) (o:=o) (h:=h) i : ℝ) -
      bb (a:=a) (o:=o) (h:=h) i)) ≤ RRank a S.D1 p h := by
  let d (i : ι) := (vInc a (o.beforeEl i) i p h : ℝ) - bInc a (o.beforeEl i) i p h
  let R (A : Finset ι) := (RRank a A p h : ℝ)
  have accum (A : Finset ι) (inc : A ⊆ S.H)
      (closed : ∀ i ∈ A, o.beforeEl i ⊆ S.D1 ∪ A) :
      (∑ i ∈ A, d i) + R (S.D1 ∪ A) = R S.D1 := by
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      by_cases ha : A.Nonempty
      · obtain ⟨i, hi, hm⟩ := exists_max_image A o.enum.symm ha
        have eq : S.D1 ∪ A.erase i = o.beforeEl i := by
          ext k
          rw [mem_union,mem_erase]
          constructor
          · rintro (hk | ⟨ne,hk⟩)
            · exact (o.mem_beforeEl_iff i k).mpr (S.order_D1_H k hk i (inc hi))
            · exact (o.mem_beforeEl_iff i k).mpr
                (lt_of_le_of_ne (hm _ hk) (fun e => ne (o.enum.symm.injective e)))
          · intro hk
            rcases mem_union.mp (closed i hi hk) with x|x
            · exact .inl x
            · exact .inr ⟨by rintro rfl; exact o.not_mem_beforeEl _ hk,x⟩
        have ia := ih (A.erase i) (erase_ssubset hi) ((erase_subset ..).trans inc) (by
          intro k hk y hy
          rw [eq,o.mem_beforeEl_iff] 
          exact lt_of_lt_of_le ((o.mem_beforeEl_iff k y).mp hy) (hm _ (mem_erase.mp hk).2))
        rw [eq] at ia
        have eq' : S.D1 ∪ A = insert i (o.beforeEl i) := by
          rw [← eq,← union_insert,insert_erase hi]
        have inc' := (increment a (o.beforeEl i) i p h).2.2.1
        have e := (contact_eq a (o.beforeEl i) p h).2
        have e' := (contact_eq a (insert i (o.beforeEl i)) p h).2
        have step : d i + R (insert i (o.beforeEl i)) = R (o.beforeEl i) := by
          unfold d R
          have hn : vInc a (o.beforeEl i) i p h + RRank a (insert i (o.beforeEl i)) p h =
              bInc a (o.beforeEl i) i p h + RRank a (o.beforeEl i) p h := by omega
          have hr := congrArg (fun m : ℕ => (m : ℝ)) hn
          simp only [Nat.cast_add] at hr
          linarith
        rw [eq',← sum_erase_add _ _ hi,add_assoc,step]
        exact ia
      · rw [not_nonempty_iff_eq_empty.mp ha,union_empty,sum_empty,zero_add]
  have full := accum S.H (Subset.refl _) (by
    intro i hi k hk
    by_contra hx
    exact (not_lt_of_ge ((o.mem_beforeEl_iff i k).mp hk).le)
      (S.order_A1_rest i (mem_union_right _ hi) k hx))
  apply le_trans (b := ∑ i ∈ S.H, d i)
  · apply sum_le_sum_of_subset_of_nonneg (show S.high ⊆ S.H by
      rw [← S.split_union]; exact subset_union_left)
    intro i _ _
    exact sub_nonneg.mpr (by exact_mod_cast (increment a (o.beforeEl i) i p h).2.2.2)
  · exact (le_add_of_nonneg_right (show 0 ≤ R (S.D1 ∪ S.H) by unfold R; positivity)).trans_eq full

def theta := ∑ i ∈ S.H, min (vInc a (o.beforeEl i) i p h)
  (Cbin n p - vInc a (o.beforeEl i) i p h)
def psi := ∑ i ∈ S.H, min (bInc a (o.beforeEl i) i p h)
  (Cbin n p - bInc a (o.beforeEl i) i p h)

def elimination (slot : SlotHooks K n ι L n2) (r : ℕ) (k : ι → ℕ)
    (ov : ∀ i ∈ S.high, k i + bInc a (o.beforeEl i) i p h ≤ Cbin n p)
    (wit : ∀ i ∈ S.high, 100 * n^5 * k i + Cbin n p ≤ 100 * n^5 * Cbin n p ∨
      100 * vInc a (o.beforeEl i) i p h ≤ 99 * Cbin n p)
    (rank : RRank a S.D1 p h ≤ r + ∑ i ∈ S.high, k i) :
    PermExit1P3.HighElimination S.high n p (RRank a S.D1 p h) r (theta S) (psi S) where
  v i := vInc a (o.beforeEl i) i p h
  b i := bInc a (o.beforeEl i) i p h
  kept i := k i
  cap i _ := ⟨by positivity, by exact_mod_cast (increment a (o.beforeEl i) i p h).2.2.2,
    by exact_mod_cast slot.vInc_le_Cbin a (o.beforeEl i) i p h⟩
  overlap i hi := by
    rw [le_sub_iff_add_le]; exact_mod_cast ov i hi
  witness i hi := by
    dsimp only
    rw [le_sub_iff_add_le]; exact_mod_cast wit i hi
  rankStep := by
    rw [sub_le_iff_le_add', ← Nat.cast_sum]; exact_mod_cast rank
  increments := prefixBound S
  high := by
    unfold theta
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum (s := S.high) ?_)
      (sum_le_sum_of_subset_of_nonneg (show S.high ⊆ S.H by
        rw [← S.split_union]; exact subset_union_left) (fun _ _ _ => by positivity))
    intro i hi
    have hv := slot.vInc_le_Cbin a (o.beforeEl i) i p h
    have hh := (S.high_def i (by rw [← S.split_union]; exact mem_union_left _ hi)).mp hi
    rw [min_eq_right (by omega),Nat.cast_sub hv]; exact le_rfl
  distance := by
    unfold psi
    rw [Nat.cast_sum]
    refine le_trans (sum_le_sum (s := S.high) ?_)
      (sum_le_sum_of_subset_of_nonneg (show S.high ⊆ S.H by
        rw [← S.split_union]; exact subset_union_left) (fun _ _ _ => by positivity))
    intro i _
    rw [Nat.cast_min,Nat.cast_sub (slot.bInc_le_Cbin a (o.beforeEl i) i p h)]
    exact le_rfl

end Perm86.Merge
