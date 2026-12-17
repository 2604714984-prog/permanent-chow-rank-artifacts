module

public import PermExit1.MergeBook

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge.W
open PermExit1 F4_0 Finset Module LinearMap PermExit1P3
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v} [Fintype ι]
  (L : ι → Parent K n) (h : 2 ≤ n)


variable {L} {D : Finset ι}

omit [Fintype ι] in
theorem fromLine (c : LineData L D) (t : D) : FullAt (L t) h := by
  let P := L t
  let a : Fin n := ⟨0,by omega⟩
  let r (i : Fin n) := (c.u t i:K) * ((c.d a:K)*rowSign K (c.s t) a)
  have rn (i) : r i ≠ 0 := mul_ne_zero (c.u t i).ne_zero
    (mul_ne_zero (c.d a).ne_zero (sign_ne K _ _))
  have entry (j k : Fin n) :
      P (c.π t j) (pos c.o a k) = if k = j then r j else 0 := by
    rw [← coeff_linear (P (c.π t j)) (pos c.o a k)]
    unfold P
    rw [c.slots,Submodule.coe_smul_of_tower,MvPolynomial.coeff_smul,coeff_linear,sign_entry]
    simp [r,mul_ite]
  have li : LinearIndependent K P := by
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    obtain ⟨k,rfl⟩ := (c.π t).surjective i
    rw [← Equiv.sum_comp (c.π t)] at hw
    have b := congrFun hw (pos c.o a k)
    simp [Finset.sum_apply,entry] at b
    exact (mul_eq_zero.mp (by simpa using b : w (c.π t k)*r k = 0)).resolve_right (rn k)
  refine ⟨li,?_⟩
  have letter (i : Fin n) : ∃ x, slotMap P (dir K c.o a x).val = unit K {i} := by
    obtain ⟨k,rfl⟩ := (c.π t).surjective i
    refine ⟨(r k)⁻¹ • Pi.single k 1,?_⟩
    funext S
    by_cases hs : S.card = 1
    · obtain ⟨b,rfl⟩ := card_eq_one.mp hs
      obtain ⟨j,rfl⟩ := (c.π t).surjective b
      rw [dir_read,map_smul,Pi.smul_apply,row_single,entry]
      by_cases e : k = j
      · subst j; simp [unit,rn]
      · simp [unit,e,Ne.symm e]
    · rw [slotMap_support P (dir K c.o a _) S hs]
      simp [unit,show S ≠ {c.π t k} from fun e => hs (by simp [e])]
  apply top_unique
  intro x _
  have hm (S : Sub (Fin n) 2) : Pi.basisFun K _ S ∈ J_i P h := by
    rw [Pi.basisFun_apply]
    obtain ⟨b,d,bd,e⟩ := card_eq_two.mp S.property
    obtain ⟨v,hv⟩ := letter b
    obtain ⟨w,hw⟩ := letter d
    refine ⟨quad c.o a v w,quad_mem h _ _ _ _,embedLayer_injective ?_⟩
    rw [embed_phi,embed_single,quad,mulOp_val,slotMap_mul,hv,hw,sqMul_basis,e]
    simp [mulBasis,bd]
  rw [← (Pi.basisFun K (Sub (Fin n) 2)).sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)

end Perm86.Merge.W
