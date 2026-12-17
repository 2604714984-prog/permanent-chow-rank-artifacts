module

public import PermExit1.F3Cross
public import PermExit1.F3Nested

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ}
local infixl:70 " ⋆ₛ " => convolve
local infixl:70 " ∗ₛ " => sqMul

abbrev Combo (K : Type*) [Field K] (n : ℕ) := (Fin n → K) →ₗ[K] Sq K (Fin n)

def compatible (u : Combo K n) (e : Fin n → K) (X J : Ambient K n) :
    Submodule K (Combo K n) where
  carrier := {B | (∀ x, B x ∈ X) ∧ u e ∗ₛ B e ∈ J ∧
    ∀ x z, (u x ∗ₛ B z) - (u z ∗ₛ B x) ∈ J}
  zero_mem' := by simp
  add_mem' := by
    rintro B C ⟨hb,ib,jb⟩ ⟨hc,ic,jc⟩
    refine ⟨fun x ↦ X.add_mem (hb x) (hc x),?_,?_⟩
    · rw [LinearMap.add_apply,map_add];exact J.add_mem ib ic
    · intro x z
      simp only [LinearMap.add_apply,map_add,add_sub_add_comm]
      exact J.add_mem (jb x z) (jc x z)
  smul_mem' := by
    rintro c B ⟨hb,ib,jb⟩
    refine ⟨fun x ↦ X.smul_mem _ (hb x),?_,?_⟩
    · rw [LinearMap.smul_apply,map_smul];exact J.smul_mem _ ib
    · intro x z
      simp only [LinearMap.smul_apply,map_smul,← smul_sub]
      exact J.smul_mem _ (jb x z)

theorem compatibleCol (u : Combo K n) (e : Fin n → K) (X J : Ambient K n) :
    (Submodule.span K {e}).map u ⋆ₛ rowsSpace (compatible u e X J) (Submodule.span K {e}) ≤ J := by
  apply Submodule.map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change _ ≤ J.comap (sqMul (u x))
  apply rowsLe.mpr
  intro B hB z hz
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp only [Submodule.mem_comap,map_smul,LinearMap.smul_apply]
  exact J.smul_mem _ (J.smul_mem _ hB.2.1)

variable (L : Parent K n) (o : Bool) (i j : Fin n)

def rowCombo : Combo K n :=
  Fintype.linearCombination K (fun a ↦ slotMap L (X (orient o i a)))

theorem rowApply (x : Fin n → K) :
    rowCombo L o i x = ∑ a, x a • slotMap L (X (orient o i a)) := rfl

theorem rowBasis (a : Fin n) : rowCombo L o i (Pi.single a 1) = slotMap L (X (orient o i a)) := by
  simp [rowApply,Pi.single_apply,ite_smul]

def lineSpace (hn : 1 ≤ n) := graded (Phi L 1 hn)

theorem linearSlot (hn : 1 ≤ n) (a : Cell n) : slotMap L (X a) ∈ lineSpace L hn :=
  ⟨_,mem_range_self _ (cellOp K a),embed_phi L 1 hn (cellOp K a)⟩

theorem allCells (hn : 1 ≤ n) {S : Ambient K n} (h : ∀ a, slotMap L (X a) ∈ S) :
    lineSpace L hn ≤ S := by
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  obtain ⟨c,rfl⟩ := firstSymbol_surj v
  rw [embed_phi]
  simp only [firstSymbol,linear_apply,map_sum,map_smul]
  exact S.sum_mem (fun _ _ ↦ S.smul_mem _ (h _))

variable [CharZero K] (n2 : 2 ≤ n)

theorem rowSquare :
    range (rowCombo L o i) ⋆ₛ range (rowCombo L o i) ≤ graded (J_i L n2) := by
  apply Submodule.map₂_le.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  simp only [rowApply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  rw [← slotMap_mul]
  exact physMem L n2 (axisQuad K n2 _ _ (by cases o <;> simp [orient]))

theorem rowExchange (x z : Fin n → K) :
    (rowCombo L o i x ∗ₛ rowCombo L o j z) - (rowCombo L o i z ∗ₛ rowCombo L o j x) ∈
      graded (J_i L n2) := by
  have f (v w : Fin n → K) :
      rowCombo L o i v ∗ₛ rowCombo L o j w = ∑ a, ∑ b, (v a * w b) • slotMap L
        (X (orient o i a) * X (orient o j b)) := by
    rw [rowApply,rowApply,map_sum sqMul,LinearMap.sum_apply]
    simp only [map_smul,LinearMap.smul_apply,map_sum,slotMap_mul,smul_smul,mul_comm]
  rw [f,f,Finset.sum_comm (f := fun a b ↦ (z a * x b) • slotMap L
    (X (orient o i a) * X (orient o j b))),← sum_sub_distrib]
  apply Submodule.sum_mem
  intro a _
  rw [← sum_sub_distrib]
  apply Submodule.sum_mem
  intro b _
  rw [mul_comm (z b),← smul_sub,← map_sub]
  exact Submodule.smul_mem _ _ (physMem L n2 (rectQuad K n2 o i j a b))

def rowPack (a : Fin n) := compatible (rowCombo L o i) (Pi.single a 1)
  (lineSpace L (by omega)) (graded (J_i L n2))

theorem inRowPack (a : Fin n) : rowCombo L o j ∈ rowPack L o i n2 a := by
  refine ⟨fun x ↦ ?_,?_,rowExchange L o i j n2⟩
  · rw [rowApply]
    exact Submodule.sum_mem _ (fun _ _ ↦ Submodule.smul_mem _ _ (linearSlot L _ _))
  · rw [rowBasis,rowBasis,← slotMap_mul]
    exact physMem L n2 (axisQuad K n2 _ _ (by cases o <;> simp [orient]))

def colSide (a : Fin n) :=
  rowsSpace (rowPack L o i n2 a) (Submodule.span K {Pi.single a 1})

theorem colMember (a : Fin n) : slotMap L (X (orient o j a)) ∈ colSide L o i n2 a := by
  rw [← rowBasis]
  exact rowsLe.mp (le_refl (colSide L o i n2 a)) _ (inRowPack L o i j n2 a) _
    (Submodule.subset_span (Set.mem_singleton _))

theorem rowsTotal (a : Fin n) :
    rowsSpace (rowPack L o i n2 a) ⊤ = lineSpace L (by omega) := by
  refine le_antisymm (rowsLe.mpr fun _ h x _ ↦ h.1 x) (allCells L _ ?_)
  rintro ⟨u,v⟩
  have f (j b : Fin n) : slotMap L (X (orient o j b)) ∈ rowsSpace (rowPack L o i n2 a) ⊤ := by
    rw [← rowBasis]
    exact rowsLe.mp le_rfl _ (inRowPack L o i j n2 a) _ Submodule.mem_top
  cases o
  · exact f u v
  · exact f v u

omit [CharZero K] in
theorem lineDim (hn : 1 ≤ n) :
    finrank K (lineSpace L hn) = width L hn := by
  exact ((Phi L 1 hn).equivMapOfInjective _ embedLayer_injective).finrank_eq.symm

theorem onCross (a : Fin n) :
    ∃ V ≤ lineSpace L (by omega),
      finrank K (range (rowCombo L o i)) +
      finrank K ↥(range (rowCombo L o i) ⊔ colSide L o i n2 a) ≤
        finrank K V + width L (by omega) ∧
      slotPower V 5 ⋆ₛ lineSpace L (by omega) ≤ slotPower (graded (J_i L n2)) 3 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have ex : exchanges (rowPack L o i n2 a) (rowCombo L o i) (graded (J_i L n2)) :=
    fun B h ↦ h.2.2
  have ir := inRowPack L o i i n2 a
  obtain ⟨V,hv,dim,inc⟩ := crossSpace (Submodule.span K {Pi.single a 1})
    ex ir (rowSquare L o i n2) (compatibleCol ..)
  rw [rowsTotal,lineDim] at dim
  rw [rowsTotal] at inc
  refine ⟨V,hv.trans ?_,dim,inc⟩
  rintro _ ⟨x,rfl⟩
  exact ir.1 x

end PermExit1.F3
