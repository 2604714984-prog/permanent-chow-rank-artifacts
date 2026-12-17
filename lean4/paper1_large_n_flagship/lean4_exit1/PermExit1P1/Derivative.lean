module

public import PermExit1P1.Gap

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N k s : ℕ}

def adjoin (A : Slice N k) (i : Fin N) (h : i ∉ A.val) : Slice N (k+1) :=
  ⟨insert i A.val,by rw [card_insert_of_notMem h,A.property]⟩

def strip (B : Slice N (k+1)) (i : Fin N) (h : i ∈ B.val) : Slice N k :=
  ⟨B.val.erase i,by rw [card_erase_of_mem h,B.property,Nat.add_sub_cancel]⟩

def decCoeff (c : ArrayAt N (k+1)) (i : Fin N) (A : Slice N k) :=
  if h : i ∉ A.val then c (adjoin A i h) else 0

theorem decTransfer (c : ArrayAt N (k+1)) (i : Fin N) (g : Finset (Fin N) → ℝ) (f : ℝ → ℝ)
    (hf : f 0 = 0) :
    ∑ A, g A.val * f (decCoeff c i A) =
      ∑ B ∈ univ.filter (fun B : Slice N (k+1) => i ∈ B.val), g (B.val.erase i) * f (c B) := by
  rw [← sum_subset (filter_subset (fun A : Slice N k => i ∉ A.val) univ)
    (fun A _ h => by
      have hi : i ∈ A.val := by simpa using h
      simp [decCoeff,hi,hf])]
  refine sum_bij' (fun A h => adjoin A i (mem_filter.mp h).2)
    (fun B h => strip B i (mem_filter.mp h).2)
    (fun A h => mem_filter.mpr ⟨mem_univ _,mem_insert_self ..⟩)
    (fun B h => mem_filter.mpr ⟨mem_univ _,notMem_erase i B.val⟩) ?_ ?_ ?_
  · intro A h
    exact Subtype.ext (erase_insert (mem_filter.mp h).2)
  · intro B h
    exact Subtype.ext (insert_erase (mem_filter.mp h).2)
  · intro A h
    simp [decCoeff,adjoin,(mem_filter.mp h).2]

theorem decSquares (c : ArrayAt N (k+1)) :
    ∑ i, (decCoeff c i ⬝ᵥ decCoeff c i) = ((k:ℝ)+1)*(c ⬝ᵥ c) := by
  have eq (i) : decCoeff c i ⬝ᵥ decCoeff c i =
      ∑ B : Slice N (k+1), if i ∈ B.val then c B * c B else 0 := by
    simpa only [dotProduct,one_mul,sum_filter] using
      decTransfer c i (fun _ => 1) (fun a => a*a) (by simp)
  simp_rw [eq]
  rw [sum_comm,dotProduct,Finset.mul_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [← sum_filter,show univ.filter (fun i => i ∈ B.val) = B.val by ext; simp,
    sum_const,nsmul_eq_mul,B.property,Nat.cast_add,Nat.cast_one]

theorem decHarmonic {c : ArrayAt N (k+1)} (hc : c ∈ harmonic N (k+1)) (i : Fin N) :
    decCoeff c i ∈ harmonic N k := by
  cases k with
  | zero => simp [harmonic]
  | succ k =>
    rw [harmonic,ite_eq_right (by omega),Nat.add_sub_cancel,LinearMap.mem_ker,mulVecLin_apply]
    rw [harmonic,ite_eq_right (by omega),Nat.add_sub_cancel,LinearMap.mem_ker,mulVecLin_apply] at hc
    funext A
    simp only [mulVec,dotProduct,transpose_apply,inc,of_apply,Pi.zero_apply]
    have e := decTransfer c i (fun X => if A.val ⊆ X then 1 else 0) id rfl
    simp only [id_eq] at e
    rw [e,sum_filter]
    by_cases hi : i ∈ A.val
    · refine sum_eq_zero fun B _ => ?_
      have h : ¬ A.val ⊆ B.val.erase i := fun h => notMem_erase i _ (h hi)
      simp [h]
    have h := congrFun hc (adjoin A i hi)
    simp only [mulVec,dotProduct,transpose_apply,inc,of_apply,Pi.zero_apply,adjoin,
      insert_subset_iff] at h
    refine Eq.trans (sum_congr rfl fun B _ => ?_) h
    have he : A.val ⊆ B.val.erase i ↔ A.val ⊆ B.val := by
      simp only [Finset.subset_iff,mem_erase]
      exact ⟨fun h a ha => (h ha).2,fun h a ha =>
        ⟨by rintro rfl; exact hi ha,h ha⟩⟩
    simp only [he,ite_and]
    split_ifs <;> simp

theorem decIdentity (c : ArrayAt N (k+1)) (S : Slice N s) (i : Fin N) (hi : i ∉ S.val) :
    (inc N (k+1) (s+1) *ᵥ c) (adjoin S i hi) =
      (inc N (k+1) s *ᵥ c) S + (inc N k s *ᵥ decCoeff c i) S := by
  simp only [mulVec,dotProduct,inc,of_apply,adjoin]
  have e := decTransfer c i (fun X => if X ⊆ S.val then 1 else 0) id rfl
  simp only [id_eq] at e
  rw [e,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun B _ => ?_
  have he : B.val ⊆ insert i S.val ↔ B.val.erase i ⊆ S.val := by
    simp only [Finset.subset_iff,mem_erase,mem_insert]
    grind
  have hb : B.val ⊆ S.val ↔ i ∉ B.val ∧ B.val.erase i ⊆ S.val := by
    by_cases h : i ∈ B.val
    · simp [h,show ¬ B.val ⊆ S.val from fun H => hi (H h)]
    simp [h]
  simp only [he,hb]
  split_ifs <;> grind

end Perm86.P1
