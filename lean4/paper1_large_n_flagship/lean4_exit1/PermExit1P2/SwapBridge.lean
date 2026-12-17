module

public import PermExit1P2.LayerCross

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

def through (F : Flags n → Flags n → ℝ) (S T U : Flags n) :=
  if S ⊆ U ∧ T ⊆ U ∧ T ≠ S then F S U else 0

theorem throughSum (F : Flags n → Flags n → ℝ) (k : ℕ) :
    ∑ S ∈ all n k, ∑ T ∈ all n k, ∑ U ∈ all n (k+1), through F S T U =
      (k:ℝ)*boundary n k F := by
  rw [boundary,mul_sum]
  refine sum_congr rfl fun S hs => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun U hu => ?_
  by_cases h : S ⊆ U
  · let R := (all n k).filter (· ⊆ U)
    have a : S ∈ R := mem_filter.mpr ⟨hs,h⟩
    have g : (R.erase S).card=k := by rw [card_erase_of_mem a,down hu];omega
    have e : (all n k).filter (fun T => S ⊆ U ∧ T ⊆ U ∧ T ≠ S) = R.erase S := by
      ext T
      simp [h,R];tauto
    rw [ite_eq_left h]
    unfold through
    rw [← sum_filter,e,sum_const,nsmul_eq_mul,g]
  simp [through,h]

theorem viaOne (f g : Flags n → ℝ) (hs : S ∈ all n k) (T : Flags n) :
    (if edge S T then max (f S-f T) 0 else 0) ≤
    ∑ U ∈ all n (k+1), (through (fun V W => max (f V-g W) 0) S T U +
      through (fun V W => max (g W-f V) 0) T S U) := by
  have p : ∀ U ∈ all n (k+1), 0 ≤ through (fun V W => max (f V-g W) 0) S T U +
      through (fun V W => max (g W-f V) 0) T S U := by
    intro U _
    unfold through
    split_ifs <;> positivity
  split
  · next h =>
    have a : S ∪ T ∈ all n (k+1) := by
      rw [memAll,← sdiff_union_of_subset (subset_union_left (s₁:=S) (s₂:=T))]
      rw [union_sdiff_left,card_union_of_disjoint (disjoint_left.mpr (fun _ z => (mem_sdiff.mp z).2)),h.2,memAll.mp hs,add_comm]
    have d : S ≠ T := by
      intro e
      have b := h.1
      simp [e] at b
    apply le_trans _ (single_le_sum p a)
    unfold through
    rw [ite_eq_left (show S ⊆ S ∪ T ∧ T ⊆ S ∪ T ∧ T ≠ S from
      ⟨subset_union_left,subset_union_right,d.symm⟩),
      ite_eq_left (show T ⊆ S ∪ T ∧ S ⊆ S ∪ T ∧ S ≠ T from
      ⟨subset_union_right,subset_union_left,d⟩)]
    dsimp only
    refine max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith only [le_max_left (f S-g (S ∪ T)) 0,le_max_left (g (S ∪ T)-f T) 0]
  exact sum_nonneg p

theorem exitBound (f g : Flags n → ℝ) (k : ℕ) :
    exitCount (all n k) f ≤ k*boundary n k (fun S T => max (f S-g T) 0)+
      k*boundary n k (fun S T => max (g T-f S) 0) := by
  have e := sum_le_sum (s:=all n k) (fun S hs =>
    sum_le_sum (s:=all n k) (fun T _ => viaOne f g hs T))
  simp only [sum_add_distrib] at e
  rw [throughSum] at e
  apply e.trans_eq
  congr 1
  rw [sum_comm,throughSum]

theorem swapExit (f g : Flags n → ℝ) (k : ℕ) :
    beta n k f ≤ forward n k f g + backward n k f g := by
  have e := exitBound f g k
  have u : (n.choose k:ℝ)*k*↑(n-k:ℕ) = k*edges n k := by rw [edges];ring
  rw [beta,u,forward,backward,← add_div]
  by_cases h : k=0
  · rw [h,Nat.cast_zero,zero_mul,div_zero]
    exact div_nonneg (add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> positivity)) (by unfold edges;positivity)
  have p : (0:ℝ)<k := by positivity
  apply (div_le_div_of_nonneg_right e (by unfold edges;positivity : 0 ≤ k*edges n k)).trans_eq
  rw [← mul_add,mul_div_mul_left _ _ p.ne']

