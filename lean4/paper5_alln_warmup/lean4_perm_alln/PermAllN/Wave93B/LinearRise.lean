module
public import PermAllN.Wave93B.TagSupport
public import PermAllN.Wave93.Intersection

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
set_option maxHeartbeats 1200000
open MvPolynomial Board
open scoped Pointwise
variable {K I : Type*} [Field K] {j : ℕ}

variable [CharZero K]

theorem linear_inj (L : Parent K n) (q : Op K n 1) (hq : ∀ i, slotMap L q.val {i} ≠ 0)
    (hj : 2*j<n) (x : Layer K (Fin n) j) (he : layerMul x (read L 1 q) = 0) : x=0 := by
  let d (i : Fin n) := (slotMap L q.val {i})⁻¹
  have hd : ∀ i, d i ≠ 0 := fun i => inv_ne_zero (hq i)
  have hu : scale d (slotMap L q.val) = Block.vec K univ := by
    funext S
    by_cases h : S.card=1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      simp [Block.vec,scale,d,unit,Finset.sum_apply,hq]
    change (∏ i ∈ S,d i)*slotMap L q.val S = _
    rw [slotMap_support L q S h,mul_zero]
    symm
    unfold Block.vec
    rw [Finset.sum_apply]
    exact sum_eq_zero fun i _ => by simp [unit,show S≠{i} by grind]
  have hz : Block.U K univ (scale d (embedLayer x)) = 0 := by
    change sqMul _ _ = _
    rw [← hu,← scale_sq,sqMul_comm,← embed_read,← embedLayer_layerMul,he,map_zero,map_zero]
  funext A
  by_contra hn
  have hA : scale d (embedLayer x) A.val ≠ 0 := by
    change (∏ i ∈ A.val,d i)*embedLayer x A.val ≠ 0
    rw [embedLayer_sub]
    exact mul_ne_zero (prod_ne_zero_iff.mpr (fun i _ => hd i)) hn
  have hi := (Block.ladder (K:=K) (univ : Face n)).height (fun _ => True)
    (fun _ _ => trivial) n (fun y _ => Block.nil _ y) 0 _ trivial (by rw [pow_one];exact hz)
    A.val hA
  simp [Block.weight,A.property] at hi
  omega

variable [Fintype I]
theorem all_linear (L : I → Parent K n) (hl : ∀ i t, L i t ≠ 0) :
    ∃ q : Op K n 1, ∀ i t, slotMap (L i) q.val {t} ≠ 0 := by
  let f (p : I × Fin n) : Op K n 1 →ₗ[K] K := {
    toFun := fun q => slotMap (L p.1) q.val {p.2}
    map_add' := by intros;simp
    map_smul' := by intros;simp }
  let T (p : I × Fin n) : Op K n 1 →ₗ[K] Module.End K K :=
    { toFun := fun q => f p q • LinearMap.id
      map_add' := by intros;rw [map_add,add_smul]
      map_smul' := by intros;rw [map_smul,smul_assoc];rfl }
  obtain ⟨q,hq⟩ := simultaneous T univ
  refine ⟨q,?_⟩
  intro i t
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hl i t)
  let p : Op K n 1 := ⟨MvPolynomial.X a,isHomogeneous_X K a⟩
  have hn : f (i,t) p ≠ 0 := by
    change slotMap (L i) (MvPolynomial.X a) {t} ≠ 0
    rwa [slotMap_X]
  have hp : Function.Injective (T (i,t) p) := fun _ _ h => mul_left_cancel₀ hn h
  have hi := max_inj hp (hq (i,t) (mem_univ _) p)
  intro he
  apply one_ne_zero (α:=K)
  apply hi
  change slotMap (L i) q.val {t} * 1 = slotMap (L i) q.val {t} * 0
  simp [he]

theorem rise (L : I → Parent K n) (hl : ∀ i t, L i t ≠ 0)
    (P : Finset I) (hj : 2*j<n) : a L P j ≤ a L P (j+1) := by
  obtain ⟨q,hq⟩ := all_linear L hl
  let F := oneStep (fun i : P => L i) j q
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    funext i
    exact linear_inj (L i) q (hq i) hj (x i) (congrFun hx i)
  have he : (((W L j).map (project P)).map F) ≤ (W L (j+1)).map (project P) := by
    rintro _ ⟨_,⟨_,⟨D,rfl⟩,rfl⟩,rfl⟩
    refine ⟨_,⟨mulOp D q,rfl⟩,?_⟩
    exact (step_product (fun i : P => L i) D q).symm
  have e := Submodule.finrank_mono he
  rwa [dim_map hi] at e

end Sparse

end PermAllN.Wave93B
