module

public import PermExit1P1.Derivative

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N s k : ℕ}

def edgeLoss (x : ArrayAt N s) (v : ArrayAt N (s+1)) (S : Slice N s) :=
  ∑ T : Slice N (s+1), inc N s (s+1) T S * (x S - v T)^2

theorem upEnergy (hs : s < N) (x : ArrayAt N s) (v : ArrayAt N (s+1)) :
    x ⬝ᵥ laplacian N s *ᵥ x ≤ ((s:ℝ)+1)*∑ S, edgeLoss x v S := by
  let A := inc N s (s+1)
  have he : x ⬝ᵥ laplacian N s *ᵥ x =
      ((N:ℝ)-s)*(s+1)*(x ⬝ᵥ x) - (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    rw [laplacian,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
  have hs' (S : Slice N s) : ∑ T, A T S = (N:ℝ)-s := by
    change (∑ T : Slice N (s+1), if S.val ⊆ T.val then (1:ℝ) else 0) = _
    rw [overCount _ _ hs,S.property,show N-(s+1)=N-s-1 by omega,
      Nat.choose_symm (by omega : 1 ≤ N-s),Nat.choose_one_right,Nat.cast_sub hs.le]
  have ht (T : Slice N (s+1)) : ∑ S, A T S = (s:ℝ)+1 := by
    change (∑ S : Slice N s, if S.val ⊆ T.val then (1:ℝ) else 0) = _
    rw [underCount,T.property,Nat.choose_succ_self_right,Nat.cast_add,Nat.cast_one]
  have hl (S) : edgeLoss x v S = ((N:ℝ)-s)*(x S*x S) +
      ∑ T, (A T S * (v T)^2 - 2*v T * (A T S * x S)) := by
    rw [← hs' S,Finset.sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold A; ring
  have he' (T) : ∑ S, (A T S * (v T)^2 - 2*v T * (A T S * x S)) =
      ((s:ℝ)+1)*(v T)^2 - 2*v T * (A *ᵥ x) T := by
    rw [sum_sub_distrib,← Finset.sum_mul,ht,← Finset.mul_sum]
    rfl
  rw [he]
  simp_rw [hl]
  rw [sum_add_distrib,← Finset.mul_sum,sum_comm]
  simp_rw [he']
  unfold dotProduct
  have hn := sum_nonneg (s := univ) (fun T _ => sq_nonneg
    ((A *ᵥ x) T - ((s:ℝ)+1)*v T))
  simp only [show ∀ T, ((A *ᵥ x) T - ((s:ℝ)+1)*v T)^2 =
    (A *ᵥ x) T * (A *ᵥ x) T + ((s:ℝ)+1)*(((s:ℝ)+1)*v T^2-2*v T*(A *ᵥ x) T)
    from fun T => by ring, sum_add_distrib,← Finset.mul_sum] at hn
  linarith

def fourth (x : ArrayAt N s) := ∑ S, (x S)^4

theorem edgeFourth (c : ArrayAt N (k+1)) (S : Slice N s) :
    let x := inc N (k+1) s *ᵥ c
    let y := inc N (k+1) (s+1) *ᵥ c
    let g := fun i => inc N k s *ᵥ decCoeff c i
    edgeLoss (fun a => (x a)^2) (fun b => (y b)^2) S ≤
      ∑ i, (8*(x S)^2*(g i S)^2+2*(g i S)^4) := by
  intro x y g
  let f (T : Slice N (s+1)) := ((x S)^2-(y T)^2)^2
  have eq : edgeLoss (fun a => (x a)^2) (fun b => (y b)^2) S =
      ∑ T ∈ univ.filter (fun T : Slice N (s+1) => S.val ⊆ T.val), f T := by
    simp only [edgeLoss,inc,of_apply,ite_mul,one_mul,zero_mul,sum_filter,f]
  rw [eq]
  have h (T : Slice N (s+1)) (hT : S.val ⊆ T.val) :
      ∃ i, i ∉ S.val ∧ insert i S.val = T.val := by
    have e : (T.val \ S.val).card = 1 := by
      rw [card_sdiff_of_subset hT,T.property,S.property,Nat.add_sub_cancel_left]
    obtain ⟨i,hi⟩ := card_eq_one.mp e
    have hm := mem_sdiff.mp (show i ∈ T.val \ S.val by rw [hi];simp)
    exact ⟨i,hm.2,by rw [← singleton_union,← hi,sdiff_union_of_subset hT]⟩
  have e : (∑ T ∈ univ.filter (fun T : Slice N (s+1) => S.val ⊆ T.val), f T) =
      ∑ i : Fin N, if hi : i ∉ S.val then f (adjoin S i hi) else 0 := by
    symm
    rw [← sum_subset (filter_subset (fun i => i ∉ S.val) univ) (fun i _ hi => by
      simp [show i ∈ S.val by simpa using hi])]
    refine sum_bij (fun i hi => adjoin S i (mem_filter.mp hi).2)
      (fun i hi => mem_filter.mpr ⟨mem_univ _,subset_insert ..⟩) ?_ ?_ ?_
    · intro i hi j hj he
      have hval : insert i S.val = insert j S.val := congrArg Subtype.val he
      have hm : i ∈ insert j S.val := hval ▸ mem_insert_self ..
      exact (mem_insert.mp hm).resolve_right (mem_filter.mp hi).2
    · intro T hT
      obtain ⟨i,hi,he⟩ := h T (mem_filter.mp hT).2
      exact ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩,Subtype.ext he⟩
    · intro i hi
      exact dite_eq_left (mem_filter.mp hi).2
  rw [e]
  refine sum_le_sum fun i _ => ?_
  split_ifs with hi
  · positivity
  · have he : y (adjoin S i hi) = x S + g i S := decIdentity c S i hi
    unfold f
    rw [he]
    nlinarith [sq_nonneg (2*x S*g i S-(g i S)^2)]
 
end Perm86.P1
