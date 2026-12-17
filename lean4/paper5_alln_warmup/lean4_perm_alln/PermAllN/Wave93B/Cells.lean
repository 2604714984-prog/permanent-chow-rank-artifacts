module
public import PermAllN.Wave93B.OneRigidity
public import PermAllN.Wave93.SliceMult

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

open MvPolynomial
abbrev cell (P : Parent K n) (g : Cell n) := slotMap P (MvPolynomial.X g)
abbrev imageY (P : Parent K n) := (Wave93.Y P).map embedLayer

theorem homog_map {a : ℕ} (U : Submodule K (Layer K (Fin n) a)) :
    ∀ x ∈ U.map embedLayer, Homog a x := by
  rintro _ ⟨x,_,rfl⟩ S h
  by_contra e
  exact h (embedLayer_ne x S e)

theorem cell_mem (P : Parent K n) (g : Cell n) : cell P g ∈ localX P 1 :=
  ⟨_,⟨⟨_,isHomogeneous_X K g⟩,rfl⟩,embed_read _ _⟩

theorem cells1 {P : Parent K n} {U : Submodule K (V K n)}
    (h : ∀ g, cell P g ∈ U) : localX P 1 ≤ U := by
  rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
  rw [embed_read]
  obtain ⟨c,rfl⟩ := (linear K n).surjective D
  rw [linear_apply,map_sum]
  exact U.sum_mem fun g _ => by rw [map_smul];exact U.smul_mem _ (h g)

theorem cells_next {P : Parent K n} {U : Submodule K (V K n)} {a : ℕ}
    (h : ∀ g, ∀ x ∈ localX P a, cell P g ⋄ x ∈ U) : localX P (a+1) ≤ U := by
  rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
  rw [embed_read,← support_sum_monomial_coeff D.val,map_sum]
  apply U.sum_mem
  intro d hd
  have he : Finsupp.degree d = a+1 :=
    (IsHomogeneous.degree_eq_sum_deg_support D.property hd).symm
  have hn : d ≠ 0 := fun e => by rw [e,map_zero] at he;omega
  obtain ⟨g,hg⟩ := Finsupp.support_nonempty_iff.mpr hn
  let b := Finsupp.single g 1
  have hl : b ≤ d := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hg))
  have hd' : b + (d-b) = d := add_tsub_cancel_of_le hl
  have hd'' : Finsupp.degree (d-b) = a := by
    rw [← hd',map_add,show Finsupp.degree b = 1 from Finsupp.degree_single g 1] at he
    omega
  let p : Op K n a := ⟨_,isHomogeneous_monomial (D.val.coeff d) hd''⟩
  have hh := h g _ (show slotMap P p.val ∈ localX P a from ⟨_,⟨p,rfl⟩,embed_read _ _⟩)
  unfold cell at hh
  rw [← slotMap_mul,show MvPolynomial.X g * p.val = monomial d (D.val.coeff d) by
    change monomial b 1 * monomial (d-b) _ = _
    rw [monomial_mul_monomial,hd',one_mul]] at hh
  exact hh

theorem cells2 {P : Parent K n} {U : Submodule K (V K n)}
    (h : ∀ g f, cell P g ⋄ cell P f ∈ U) : localX P 2 ≤ U := by
  apply cells_next (a:=1)
  intro g
  exact fun _ h' => cells1 (U:=U.comap (sqMul (cell P g))) (h g) h'

variable [CharZero K]

theorem same (P : Parent K n) (g f : Cell n) (h : g.1=f.1 ∨ g.2=f.2) :
    cell P g ⋄ cell P f ∈ imageY P := by
  refine ⟨_,⟨⟨cellPair K g f,axis_ann _ _ h⟩,rfl⟩,?_⟩
  change embedLayer (read P _ _) = _
  rw [embed_read]
  exact slotMap_mul P _ _

theorem cross (P : Parent K n) (g f : Cell n) :
    cell P g ⋄ cell P f - cell P (g.1,f.2) ⋄ cell P (f.1,g.2) ∈ imageY P := by
  refine ⟨_,⟨⟨cellPair K g f - cellPair K (g.1,f.2) (f.1,g.2),rectangle_ann g.1 f.1 g.2 f.2⟩,rfl⟩,?_⟩
  change embedLayer (read P _ _) = _
  rw [embed_read]
  change slotMap P (MvPolynomial.X g * MvPolynomial.X f -
    MvPolynomial.X (g.1,f.2) * MvPolynomial.X (f.1,g.2)) = _
  rw [map_sub,slotMap_mul,slotMap_mul]

end Star

end PermAllN.Wave93B

