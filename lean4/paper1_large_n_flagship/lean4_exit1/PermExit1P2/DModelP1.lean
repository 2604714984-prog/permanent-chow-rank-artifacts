module

public import PermExit1P2.DModel
public import PermExit1P1.Transfer

@[expose] public section
noncomputable section
namespace Perm86.P2.Transport
open Finset Module Submodule Matrix
variable {n d s : ℕ}

theorem splitIff (A B C : Flags n) :
    Disjoint A B ∧ A ∪ B = C ↔ A ⊆ C ∧ C \ A = B := by
  constructor
  · rintro ⟨h,rfl⟩
    refine ⟨subset_union_left,?_⟩
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun a => a.1.resolve_left a.2,fun a => ⟨.inr a,fun b => disjoint_left.mp h b a⟩⟩
  rintro ⟨a,rfl⟩
  refine ⟨disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi,?_⟩
  ext i
  simp only [mem_union,mem_sdiff]
  exact ⟨fun h => h.elim (fun k => a k) And.left,fun h => or_iff_not_imp_left.mpr fun v => ⟨h,v⟩⟩

theorem convolutionP1 (u : Layer ℂ n d) (v : Layer ℂ n s) :
    convolution ℂ n d s u v = P1.multiplyBy s u *ᵥ v := by
  funext C
  change (∑ p ∈ Tall.pairs C d s, u p.1 * v p.2) = _
  rw [Tall.pairs,Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.mulVec,dotProduct,P1.multiplyBy,submatrix_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,P1.raiseSet,of_apply]
  refine sum_congr rfl fun B _ => sum_congr rfl fun A _ => ?_
  by_cases h : A.val ⊆ C.val ∧ C.val \ A.val = B.val <;> simp [splitIff,h]

theorem productP1 (W : Space ℂ n d) (V : Space ℂ n s) :
    product W V = P1.productSpace W V := by
  rw [product,Submodule.map₂_eq_span_image2,P1.productSpace]
  congr 1
  ext z
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact ⟨u,hu,v,hv,(convolutionP1 u v).symm⟩
  rintro ⟨u,hu,v,hv,rfl⟩
  exact ⟨u,hu,v,hv,convolutionP1 u v⟩

end Perm86.P2.Transport
