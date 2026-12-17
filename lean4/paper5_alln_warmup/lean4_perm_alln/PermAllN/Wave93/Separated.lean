module
public import PermAllN.Wave93.MixBudget

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def atCell (axis : Bool) (r c : Fin n) : Cell n := if axis then (r,c) else (c,r)

def Separated (axis : Bool) (P : Parent K n) :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i r c, r ≠ σ i → P i (atCell axis r c) = 0

variable {axis : Bool} {P : Parent K n} {σ : Equiv.Perm (Fin n)}

theorem one_cell (h : ∀ i r c, r ≠ σ i → P i (atCell axis r c) = 0)
    (i c : Fin n) :
    slotMap P (MvPolynomial.X (atCell axis (σ i) c)) =
      P i (atCell axis (σ i) c) • unit K {i} := by
  rw [line,Fintype.sum_eq_single i]
  intro k hk
  rw [h k _ _ (fun e => hk (σ.injective e.symm)),zero_smul]

theorem one_pair (h : ∀ i r c, r ≠ σ i → P i (atCell axis r c) = 0)
    {i k : Fin n} (hik : i ≠ k) (c d : Fin n) :
    slotMap P (cellPair K (atCell axis (σ i) c) (atCell axis (σ k) d)).val =
      (P i (atCell axis (σ i) c)*P k (atCell axis (σ k) d)) • unit K {i,k} := by
  change slotMap P (MvPolynomial.X _ * MvPolynomial.X _) = _
  rw [slotMap_mul,one_cell h,one_cell h,map_smul sqMul,LinearMap.smul_apply,map_smul,sqMul_basis,
      smul_smul]
  simp [mulBasis,hik]

theorem cell_witness (h : ∀ i r c, r ≠ σ i → P i (atCell axis r c) = 0)
    (hl : ∀ i, P i ≠ 0) (i : Fin n) : ∃ c, P i (atCell axis (σ i) c) ≠ 0 := by
  obtain ⟨⟨r,c⟩,he⟩ := Function.ne_iff.mp (hl i)
  change P i (r,c) ≠ 0 at he
  cases axis
  · have hc : c = σ i := by by_contra e; exact he (h i c r e)
    exact ⟨r,by rw [← hc]; exact he⟩
  · have hr : r = σ i := by by_contra e; exact he (h i r c e)
    exact ⟨c,by rw [← hr]; exact he⟩

theorem cell_comm (K : Type*) [Field K] (a b : Cell n) :
    cellPair K a b = cellPair K b a := Subtype.ext (mul_comm _ _)

variable [CharZero K]

theorem cross_root (K : Type*) [Field K] [CharZero K] (axis : Bool) (r s c d : Fin n) :
    cellPair K (atCell axis r c) (atCell axis s d) -
      cellPair K (atCell axis r d) (atCell axis s c) ∈ J K n 2 := by
  cases axis
  · simp only [atCell,Bool.false_eq_true,ite_false]
    rw [cell_comm K (d,r)]
    exact rectangle_ann c d r s
  · exact rectangle_ann r s c d

theorem pair_witness (h : ∀ i r c, r ≠ σ i → P i (atCell axis r c) = 0)
    (hl : ∀ i, P i ≠ 0) {i k : Fin n} (hik : i ≠ k) :
    ∃ q : J K n 2, slotMap P q.val.val = unit K {i,k} := by
  obtain ⟨c,hc⟩ := cell_witness h hl i
  obtain ⟨d,hd⟩ := cell_witness h hl k
  suffices he : ∃ q : J K n 2, ∃ z : K, z ≠ 0 ∧ slotMap P q.val.val = z • unit K {i,k} by
    obtain ⟨q,z,hz,he⟩ := he
    exact ⟨z⁻¹ • q,by simp only [Submodule.coe_smul_of_tower,map_smul,he,inv_smul_smul₀ hz]⟩
  by_cases e : P k (atCell axis (σ k) c) = 0
  · refine ⟨⟨_,cross_root K axis (σ i) (σ k) c d⟩,_,mul_ne_zero hc hd,?_⟩
    simp only [Submodule.coe_sub,map_sub,one_pair h hik,e,mul_zero,zero_smul,sub_zero]
  · have ha : (atCell axis (σ i) c).1 = (atCell axis (σ k) c).1 ∨
        (atCell axis (σ i) c).2 = (atCell axis (σ k) c).2 := by cases axis <;> simp [atCell]
    exact ⟨⟨cellPair K (atCell axis (σ i) c) (atCell axis (σ k) c),axis_ann _ _ ha⟩,_,mul_ne_zero hc e,one_pair h hik c c⟩

theorem separated_full (hs : Separated axis P) (hl : ∀ i, P i ≠ 0) :
    n.choose 2 ≤ y P := by
  obtain ⟨σ,h⟩ := hs
  have ht : Y P = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ S, x S • Pi.single S (1 : K) := by
      funext T
      simp [Pi.single_apply,mul_ite]
    rw [hx]
    apply Submodule.sum_mem
    intro S _
    apply Submodule.smul_mem
    obtain ⟨i,k,hik,he⟩ := card_eq_two.mp S.property
    obtain ⟨q,hq⟩ := pair_witness h hl hik
    refine ⟨q,?_⟩
    funext T
    change slotMap P q.val.val T.val = _
    rw [hq,← he]
    simp [Pi.single_apply,unit,Subtype.ext_iff]
  rw [y,ht,finrank_top,layer_finrank]

end PermAllN.Wave93
