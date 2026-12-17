module

public import PermP4Grassmann.SubpermPlane
public import PermP4Grassmann.Polarization

/-! Identification of the ordered Hessian coordinates with actual quadratic polynomials.
On a product of two linear forms, contraction of the Hessian gives twice the product.
The same identification sends each two-term subpermanent to its board indicator. -/

@[expose] public section
noncomputable section
open MvPolynomial Finset Module
namespace PermP4Grassmann
namespace Quadratic
open Polar

variable {K : Type*} [Field K] {n : ℕ}

def hessian : Poly K n →ₗ[K] Quad K n where
  toFun F x := constantCoeff (pderiv x.1 (pderiv x.2 F))
  map_add' F G := by funext x; simp
  map_smul' c F := by
    funext x
    simp only [smul_eq_C_mul, pderiv_C_mul, map_mul, constantCoeff_C, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]

theorem hessian_prod (u v : Cell n → K) :
    hessian (linear u * linear v) = quad u v := by
  funext x
  simp only [hessian, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, deriv_linear,
    map_add, pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul, constantCoeff_C, quad]
  ring

def products (U : Submodule K (Cell n → K)) : Submodule K (Poly K n) :=
  Submodule.span K (Set.range (fun p : U × U => linear p.1.val * linear p.2.val))

theorem quad_mem {U : Submodule K (Cell n → K)} (u v : U) :
    quad u.val v.val ∈ SymSq U := by
  constructor
  · intro x y
    simp only [quad]
    ring
  · intro y
    have h : (fun x => quad u.val v.val (x,y)) = v.val y • u.val + u.val y • v.val := by
      funext x
      simp [quad, mul_comm]
    rw [h]
    exact U.add_mem (U.smul_mem _ u.property) (U.smul_mem _ v.property)

/-- Retract the coordinate basis onto U. The expansion holds for every u in U. -/
theorem projected_basis (U : Submodule K (Cell n → K)) :
    ∃ e : Cell n → U, ∀ (u : U) (x : Cell n), ∑ i, u.val i * (e i).val x = u.val x := by
  let P := U.subtype.leftInverse
  let e (i : Cell n) := P (Pi.single i 1)
  refine ⟨e, ?_⟩
  intro u x
  have eq : (∑ i, u.val i • (Pi.single i 1 : Cell n → K)) = u.val := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, univ_sum_single]
  have h : (∑ i, u.val i • e i) = u := by
    change (∑ i, u.val i • P (Pi.single i 1)) = u
    simp only [← map_smul, ← map_sum, eq]
    exact LinearMap.leftInverse_apply_of_inj U.ker_subtype u
  have hx := congrArg (fun v : U => v.val x) h
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using hx

/-- Write each column in a projected coordinate basis and symmetrize the result.
The rows also lie in U because the matrix is symmetric. -/
theorem symSq_span [CharZero K] (U : Submodule K (Cell n → K)) :
    SymSq U = Submodule.span K (Set.range (fun p : U × U => quad p.1.val p.2.val)) := by
  apply le_antisymm
  · intro q hq
    obtain ⟨e, he⟩ := projected_basis U
    let c (i : Cell n) : U := ⟨fun x => q (x,i), hq.2 i⟩
    have hsum : (∑ i, quad (e i).val (c i).val) = (2 : K) • q := by
      funext ⟨x,y⟩
      simp only [Finset.sum_apply, quad, sum_add_distrib, Pi.smul_apply, smul_eq_mul]
      have hcol (i j) : ∑ k, q (i,k) * (e k).val j = q (j,i) := by
        simp_rw [hq.1 i]
        exact he (c i) j
      simp only [c]
      rw [sum_congr rfl (fun i _ => mul_comm ((e i).val x) (q (y,i))), hcol, hcol, hq.1 x y,
        two_mul]
    rw [← inv_smul_smul₀ (two_ne_zero (α := K)) q, ← hsum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span ⟨(e i,c i),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact quad_mem _ _

theorem map_products [CharZero K] (U : Submodule K (Cell n → K)) :
    (products U).map hessian = SymSq U := by
  rw [products, Submodule.map_span, ← Set.range_comp, symSq_span]
  simp only [Function.comp_def, hessian_prod]

/-- Raw two-by-two permanent with the two rows and columns displayed. -/
def subperm (K : Type*) [Field K] (i j k l : Fin n) : Poly K n :=
  X (i,k) * X (j,l) + X (i,l) * X (j,k)

theorem unit_linear (i : Cell n) : linear (Pi.single i (1 : K)) = (X i : Poly K n) := by
  simp [linear, Pi.single_apply, ite_mul]

theorem hessian_monomial (a b : Cell n) (x : Pair n) :
    hessian (X a * X b : Poly K n) x =
      (if x.1 = a ∧ x.2 = b then (1 : K) else 0) +
      (if x.1 = b ∧ x.2 = a then (1 : K) else 0) := by
  rw [← unit_linear a, ← unit_linear b, hessian_prod]
  simp only [quad, Pi.single_apply, ite_mul, one_mul, zero_mul, ← ite_and]

theorem two_eq {a b c d : Fin n} :
    ({a,b} : Finset (Fin n)) = {c,d} ↔ a = c ∧ b = d ∨ a = d ∧ b = c := by
  rw [← Finset.coe_inj, coe_pair, coe_pair, Set.pair_eq_pair_iff]

theorem hessian_subperm (b : Board n) (i j k l : Fin n)
    (hi : b.1.val = {i,j}) (hk : b.2.val = {k,l}) :
    hessian (subperm K i j k l) = tile K b := by
  have hij := card_pair_eq_two_iff.mp (hi ▸ b.1.property : ({i,j} : Finset (Fin n)).card = 2)
  have hkl := card_pair_eq_two_iff.mp (hk ▸ b.2.property : ({k,l} : Finset (Fin n)).card = 2)
  funext ⟨⟨x,y⟩,⟨z,w⟩⟩
  simp only [subperm, map_add, Pi.add_apply, hessian_monomial, tile, rows, cols, hi, hk,
    two_eq, Prod.mk.injEq]
  grind

def subperms (K : Type*) [Field K] (n : ℕ) : Submodule K (Poly K n) :=
  Submodule.span K {p | ∃ i j k l, i ≠ j ∧ k ≠ l ∧ p = subperm K i j k l}

theorem map_subperms (K : Type*) [Field K] (n : ℕ) :
    (subperms K n).map hessian = W₂ K n := by
  rw [subperms, Submodule.map_span, W₂]
  congr 1
  ext q
  constructor
  · rintro ⟨p,⟨i,j,k,l,hij,hkl,rfl⟩,rfl⟩
    let b : Board n := (⟨{i,j},card_pair hij⟩,⟨{k,l},card_pair hkl⟩)
    exact ⟨b, (hessian_subperm b i j k l rfl rfl).symm⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨i,j,hij,hi⟩ := card_eq_two.mp b.1.property
    obtain ⟨k,l,hkl,hk⟩ := card_eq_two.mp b.2.property
    exact ⟨_,⟨i,j,k,l,hij,hkl,rfl⟩, hessian_subperm b i j k l hi hk⟩

def contract : Quad K n →ₗ[K] Poly K n where
  toFun q := ∑ i, ∑ j, C (q (i,j)) * X i * X j
  map_add' q r := by
    simp only [Pi.add_apply, map_add, add_mul, sum_add_distrib]
  map_smul' c q := by
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, smul_eq_C_mul,
      mul_sum, mul_assoc]

theorem contract_quad (u v : Cell n → K) :
    contract (quad u v) = (2 : K) • (linear u * linear v) := by
  have expand (a b : Cell n → K) :
      (∑ i, ∑ j, C (a i * b j) * X i * X j) = linear a * linear b := by
    rw [linear, linear, sum_mul]
    simp only [mul_sum, map_mul]
    exact sum_congr rfl (fun _ _ => sum_congr rfl (fun _ _ => by ring))
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, quad, map_add, add_mul, sum_add_distrib,
    expand, two_smul, mul_comm (linear v) (linear u)]

theorem contract_hessian {U : Submodule K (Cell n → K)} {F : Poly K n}
    (hF : F ∈ products U) : contract (hessian F) = (2 : K) • F := by
  induction hF using Submodule.span_induction with
  | mem p h =>
    obtain ⟨⟨u,v⟩,rfl⟩ := h
    rw [hessian_prod, contract_quad]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul c _ _ hx => rw [map_smul, map_smul, hx, smul_comm]

variable [CharZero K] {U : Submodule K (Cell n → K)}

theorem hessian_injOn (U : Submodule K (Cell n → K)) :
    Set.InjOn hessian (products U : Set (Poly K n)) := by
  intro F hF G hG h
  apply smul_right_injective (Poly K n) (two_ne_zero (α := K))
  change (2 : K) • F = (2 : K) • G
  rw [← contract_hessian hF, ← contract_hessian hG, h]

theorem hessian_mem {F : Poly K n} (hF : F ∈ subperms K n ⊓ products U) :
    hessian F ∈ W₂ K n ⊓ SymSq U := by
  rw [← map_products, ← map_subperms]
  exact ⟨Submodule.mem_map_of_mem hF.1, Submodule.mem_map_of_mem hF.2⟩

/-- The intersection statements in the original polynomial space. -/
theorem polynomial_plane_three (h : finrank K U ≤ 3) :
    subperms K n ⊓ products U = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  intro p hp
  apply hessian_injOn U hp.2 (products U).zero_mem
  have hq := hessian_mem hp
  rw [subperm_plane_three h] at hq
  rw [map_zero]
  exact hq

theorem polynomial_plane_four (h : finrank K U = 4) :
    finrank K (subperms K n ⊓ products U : Submodule K (Poly K n)) ≤ 1 := by
  let S : Submodule K (Poly K n) := subperms K n ⊓ products U
  let D : Submodule K (Quad K n) := W₂ K n ⊓ SymSq U
  let f : S →ₗ[K] D := (hessian.comp S.subtype).codRestrict D (fun F => hessian_mem F.property)
  have hf : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    exact hessian_injOn U p.property.2 q.property.2 (congrArg Subtype.val he)
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans (subperm_plane_four h)

end Quadratic
end PermP4Grassmann
