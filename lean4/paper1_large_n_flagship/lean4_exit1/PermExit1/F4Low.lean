module

public import PermExit1.F4Rigidity

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {L : ι → Parent K n} {D H B : Finset ι}

open scoped Classical in
def front (D H : Finset ι) := D ∪ H

theorem low_induction {π : IndexOrder ι} (part : Ordered π D H B)
    (j) (hj : j ≤ n) (q : Op K n j) (h : q ∈ IF L (front D H) j hj)
    (step : ∀ k ∈ B, q ∈ IF L (predSet π k) j hj → act q.val (term (L k)).val = 0) :
    q ∈ IF L B j hj := by
  classical
  rw [mem_IF]
  have aux (m : ℕ) (k) (hk : k ∈ B) (hm : (π.enum.symm k).val < m) :
      act q.val (term (L k)).val = 0 := by
    induction m generalizing k with
    | zero => omega
    | succ m ih =>
      apply step k hk
      rw [mem_IF]
      intro i hi
      have hl := (pred_iff π i k).mp hi
      rcases (split_order part i).1 with hd|hh|hb
      · exact (mem_IF _ _ _ _ _).mp h i (mem_union.mpr (.inl hd))
      · exact (mem_IF _ _ _ _ _).mp h i (mem_union.mpr (.inr hh))
      · exact ih i hb (by omega)
  exact fun k hk => aux π.m k hk (π.enum.symm k).isLt

variable [Fintype ι] [CharZero K] {w : ι → K} {n3 : 3 ≤ n} {i k : ι}
  (ord : WOrder w L n3 D H B)

theorem low_p : IF L (front D H) ord.sizes.p ord.sizes.pn ≤ IF L B ord.sizes.p ord.sizes.pn := by
  intro q hq
  apply low_induction ord.partition _ _ q hq
  intro k hk h
  have hz := (ord.low k hk).1
  unfold vInc Vij at hz
  rw [ordinary_ker,Submodule.finrank_eq_zero] at hz
  rw [← mem_Ann _ ord.sizes.pn q,← read_ker,mem_ker]
  exact (show read (L k) _ ord.sizes.pn q ∈ (⊥ : Submodule K _) by
    rw [← hz]; exact ⟨⟨q,h⟩,rfl⟩)

def Joint (L : ι → Parent K n) (D : Finset ι) (j) (hj : j ≤ n) :=
  IF L D j hj ⊓ IP K n j hj

theorem low_h : Joint L (front D H) ord.sizes.h ord.sizes.hn ≤ IF L B ord.sizes.h ord.sizes.hn := by
  intro q hq
  apply low_induction ord.partition _ _ q hq.1
  intro k hk h
  have hz := (ord.low k hk).2
  unfold bInc Nij at hz
  rw [ordinary_ker,Submodule.finrank_eq_zero] at hz
  rw [← mem_Ann _ ord.sizes.hn q,← read_ker,mem_ker]
  exact (show read (L k) _ ord.sizes.hn q ∈ (⊥ : Submodule K _) by
    rw [← hz]; exact ⟨⟨q,h,hq.2⟩,rfl⟩)

omit [Fintype ι] [CharZero K] in
theorem joint_mul {j d : ℕ} (h : j+d ≤ n) (a : Op K n j) (b : Op K n d)
    (ha : a ∈ Joint L D j (by omega)) : mulOp a b ∈ Joint L D (j+d) h := by
  constructor
  · apply (mem_IF _ _ _ _ _).mpr
    intro i hi
    rw [mulOp_val,mul_comm,act_mul,(mem_IF _ _ _ _ _).mp ha.1 i hi,map_zero]
  · apply (mem_Ann _ _ _).mpr
    rw [mulOp_val,mul_comm,act_mul,(mem_Ann _ _ _).mp ha.2,map_zero]

theorem low_pass {j : ℕ} (hj : j ≤ n) (size : j = ord.sizes.h ∨ j+1 = ord.sizes.h)
    (hk : k ∈ B) (q : Op K n j) (ha : q ∈ Joint L (rest D H i) j hj)
    (hi : act q.val (term (L i)).val = 0) : act q.val (term (L k)).val = 0 := by
  classical
  have hf : q ∈ Joint L (front D H) j hj := by
    refine ⟨(mem_IF _ _ _ _ _).mpr ?_,ha.2⟩
    intro t ht
    by_cases ne : t = i
    · subst t;exact hi
    apply (mem_IF _ _ _ _ _).mp ha.1
    exact mem_union.mpr ((mem_union.mp ht).imp_right (fun h => mem_erase.mpr ⟨ne,h⟩))
  have hn := ord.sizes.hn
  rcases size with rfl|he
  · exact (mem_IF _ _ _ _ _).mp (low_h ord hf) k hk
  · have hpass : Joint L (front D H) (j+1) (by omega) ≤ IF L B (j+1) (by omega) := by
      have aux (s : ℕ) (h : s = ord.sizes.h) (hs : s ≤ n) :
          Joint L (front D H) s hs ≤ IF L B s hs := by subst s;exact low_h ord
      exact aux _ he _
    have hz (g) : pderiv g (act q.val (term (L k)).val) = 0 := by
      rw [← act_X,← act_mul,mul_comm]
      exact (mem_IF _ _ _ _ _).mp (hpass (joint_mul _ q (cellOp K g) hf)) k hk
    have e := euler (diff hj q (term (L k)))
    simp only [diff_val,hz,mul_zero,sum_const_zero] at e
    exact (smul_eq_zero.mp e.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

end PermExit1.F4_W
