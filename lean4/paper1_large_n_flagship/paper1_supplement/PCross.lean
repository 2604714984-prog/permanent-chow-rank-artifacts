import PCrossAlgebra
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
Concentration on a cross in the ordinary symmetric algebra of the actual
first image. The quadratic subspace is the image of PermExit1.J_0 under
ordinary symmetric multiplication. No square-free algebra is used here.
-/

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
noncomputable section
namespace Paper1
namespace Cross
open PermExit1 F3 Module LinearMap Finset
universe u v w
variable {K : Type u} [Field K] {n : ℕ} {V : Type v} [AddCommGroup V] [Module K V]
    {A : Type w} [CommRing A] [Algebra K A]

/-- Realize the ordinary symmetric square as products under f. -/
def symImage (f : V →ₗ[K] A) : SymSquare K V →ₗ[K] A :=
  symLift (((LinearMap.mul K A).compl₂ f).comp f) (fun x y => mul_comm (f x) (f y))

variable (L : Parent K n)
section
variable (hn : 1 ≤ n) (o : Bool) (i j : Fin n)

def x (g : Cell n) : Phi L 1 hn := (phi L 1 hn).rangeRestrict (cellOp K g)

/-- A row for o=false, or a column for o=true. -/
def axis := Submodule.span K (Set.range fun a => x L hn (orient o i a))

def row : (Fin n → K) →ₗ[K] Phi L 1 hn :=
  Fintype.linearCombination K (fun a => x L hn (orient o i a))

theorem row_apply (v : Fin n → K) : row L hn o i v = ∑ b, v b • x L hn (orient o i b) := rfl

theorem row_basis (a : Fin n) : row L hn o i (Pi.single a 1) = x L hn (orient o i a) := by
  simp [row_apply, Pi.single_apply, ite_smul]

theorem row_range : range (row L hn o i) = axis L hn o i := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [row_apply]
    exact Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact ⟨_, row_basis L hn o i b⟩

end

theorem one_le {m : ℕ} (h : 2 ≤ m) : 1 ≤ m := (show 1 ≤ 2 by decide).trans h

variable (o : Bool) (i j : Fin n) (n2 : 2 ≤ n) (f : Phi L 1 (Cross.one_le n2) →ₗ[K] A)

private theorem cell_product [CharZero K] (a b : Cell n) :
    symImage f (symSquareMap (phi L 1 (Cross.one_le n2)).rangeRestrict (cellPair K a b)) =
      f (x L (Cross.one_le n2) a) * f (x L (Cross.one_le n2) b) := by
  change symImage f (symSquareMap (phi L 1 (Cross.one_le n2)).rangeRestrict
    (mulOp (cellOp K a) (cellOp K b))) = _
  rw [symSquareMap_mul]
  rfl

private theorem row_square [CharZero K] :
    (axis L (Cross.one_le n2) o i).map f * (axis L (Cross.one_le n2) o i).map f ≤
      (J_0 L n2).map (symImage f) := by
  rw [← row_range]
  apply Submodule.mul_le.mpr
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩ _ ⟨_, ⟨w, rfl⟩, rfl⟩
  rw [row_apply, row_apply, map_sum, map_sum, Finset.sum_mul]
  simp only [map_smul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  apply Submodule.smul_mem
  apply Submodule.smul_mem
  exact ⟨_, ⟨_, (axisQuad K n2 (orient o i a) (orient o i b)
    (by cases o <;> simp [orient])).property, rfl⟩, cell_product L n2 f _ _⟩

private theorem row_mem [CharZero K] :
    row L (Cross.one_le n2) o j ∈ rows f (row L (Cross.one_le n2) o i) ((J_0 L n2).map (symImage f)) := by
  intro v w
  have h (v w : Fin n → K) :
      f (row L (Cross.one_le n2) o i v) * f (row L (Cross.one_le n2) o j w) =
      ∑ a, ∑ b, (v a * w b) • (f (x L (Cross.one_le n2) (orient o i a)) *
        f (x L (Cross.one_le n2) (orient o j b))) := by
    rw [row_apply, row_apply, map_sum, map_sum, Finset.sum_mul]
    simp only [map_smul, Finset.mul_sum, mul_smul_comm, smul_smul, mul_comm]
  rw [h, h, Finset.sum_comm (f := fun a b => (w a * v b) •
    (f (x L (Cross.one_le n2) (orient o i a)) * f (x L (Cross.one_le n2) (orient o j b)))),
    ← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro a _
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro b _
  rw [mul_comm (w b), ← smul_sub]
  apply Submodule.smul_mem
  refine ⟨_, ⟨_, (rectQuad K n2 o i j a b).property, rfl⟩, ?_⟩
  simp only [rectQuad, map_sub]
  rw [cell_product L n2 f, cell_product L n2 f]

private theorem all_cells (Y : Submodule K A) (h : ∀ g : Cell n, f (x L (Cross.one_le n2) g) ∈ Y) :
    range f ≤ Y := by
  rintro _ ⟨⟨_, ⟨v, rfl⟩⟩, rfl⟩
  change f ((phi L 1 (Cross.one_le n2)).rangeRestrict v) ∈ Y
  obtain ⟨c, rfl⟩ := firstSymbol_surj v
  rw [← cellOp_sum]
  simp only [map_sum, map_smul]
  exact Y.sum_mem (fun g _ => Y.smul_mem _ (h g))

/-- Dimension loss at most the codimension of the cross, with the same
row serving at every exchange. -/
theorem oriented [CharZero K] :
    ∃ D : Submodule K (Phi L 1 (Cross.one_le n2)), D ≤ axis L (Cross.one_le n2) o i ∧ finrank K (axis L (Cross.one_le n2) o i) +
      finrank K ↥(axis L (Cross.one_le n2) o i ⊔ axis L (Cross.one_le n2) (!o) j) ≤
        finrank K D + width L (Cross.one_le n2) ∧
      (D.map f) ^ 5 * range f ≤ ((J_0 L n2).map (symImage f)) ^ 3 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have corner : row L (Cross.one_le n2) o i (Pi.single j 1) ∈ axis L (Cross.one_le n2) (!o) j := by
    rw [row_basis]
    exact Submodule.subset_span ⟨i, by cases o <;> rfl⟩
  have sq := row_square L o i n2 f
  rw [← row_range] at sq
  rw [← row_range L _ o i]
  refine on_cross f _ _ _ _ corner sq (row_square L (!o) j n2 f) ?_ ?_
  · intro Y hY
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    have t := hY _ (row_mem L o i a n2 f)
    rw [row_basis] at t
    cases o <;> exact t
  · intro Y hY
    apply all_cells L n2 f
    rintro ⟨a, b⟩
    have cell (s t : Fin n) : f (x L (Cross.one_le n2) (orient o s t)) ∈ Y := by
      rw [← row_basis]
      exact hY _ (row_mem L o i s n2 f) _
    cases o
    · exact cell a b
    · exact cell b a

/-- The exact fractions 999/1000 and 997/2000, over any commutative algebra. -/
theorem fraction [CharZero K]
    (big : 999 * width L (Cross.one_le n2) ≤ 1000 *
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j)) :
    ∃ D : Submodule K (Phi L 1 (Cross.one_le n2)), 997 * width L (Cross.one_le n2) ≤ 2000 * finrank K D ∧
      (D.map f) ^ 5 * range f ≤ ((J_0 L n2).map (symImage f)) ^ 3 := by
  have hs := Submodule.finrank_sup_add_finrank_inf_eq
    (axis L (Cross.one_le n2) false i) (axis L (Cross.one_le n2) true j)
  by_cases h : finrank K (axis L (Cross.one_le n2) true j) ≤ finrank K (axis L (Cross.one_le n2) false i)
  · obtain ⟨D, _, hd, hi⟩ := oriented L false i j n2 f
    change finrank K (axis L (Cross.one_le n2) false i) +
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j) ≤
      finrank K D + width L (Cross.one_le n2) at hd
    exact ⟨D, by omega, hi⟩
  · obtain ⟨D, _, hd, hi⟩ := oriented L true j i n2 f
    rw [sup_comm] at hd
    change finrank K (axis L (Cross.one_le n2) true j) +
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j) ≤
      finrank K D + width L (Cross.one_le n2) at hd
    exact ⟨D, by omega, hi⟩

end Cross

open PermExit1 Cross Module LinearMap
universe u

/-- Lemma "Concentration on a cross", in Sym(Φ₁) before quotienting by
slot squares. The row and column need only span 0.999 of the actual width.
The conclusion gives dimension at least 0.4985 of that width. -/
theorem concentration_on_a_cross {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (L : Parent K n) (n2 : 2 ≤ n) (i j : Fin n)
    (big : 999 * width L (Cross.one_le n2) ≤ 1000 *
      finrank K ↥(axis L (Cross.one_le n2) false i ⊔ axis L (Cross.one_le n2) true j)) :
    ∃ D : Submodule K (Phi L 1 (Cross.one_le n2)), 997 * width L (Cross.one_le n2) ≤ 2000 * finrank K D ∧
      (D.map (SymmetricAlgebra.ι K _)) ^ 5 *
        range (SymmetricAlgebra.ι K (Phi L 1 (Cross.one_le n2))) ≤
      ((J_0 L n2).map (symImage (SymmetricAlgebra.ι K _))) ^ 3 :=
  fraction L i j n2 (SymmetricAlgebra.ι K _) big

end Paper1
