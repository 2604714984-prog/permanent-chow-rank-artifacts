module
public import PermExit4.Physical

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

theorem seed_lower (s : Slots K (Grid (n+1)) (n+1)) {c : K}
    (hs : supported (coefficients (ordinary s)) c)
    (x : Fin m → Torus K (n+1)) (l : Fin m → K)
    (h : ∑ i, l i • ordinary (scaleSlots (x i) s) = permanent K (n+1)) :
    2^n ≤ m := by
  apply toric_lower hs x l
  rw [← physical_target, ← h]
  simp_rw [← physical_scaling]
  funext q
  rw [Finset.sum_apply,coefficients,MvPolynomial.coeff_sum]
  rfl

variable [CharZero K]

theorem anchor {F : Coeff K n} {c : K} (hs : supported F c) (hm : 0 < m)
    (x : Fin m → Torus K n) {q : Index n} (hq : matching q) :
    (∑ i, normalize F c m (x i)) q = 1 := by
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hc := hs.1
  rw [Finset.sum_apply]
  simp only [normalize,char_match _ hq,hs.2.1 _ hq,Units.val_one,mul_one,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

/-- The same normalized family admits all local cancellations but no short solution. -/
theorem strict_separation {F : Coeff K (n+1)} {c : K} (hs : supported F c)
    (hm : 0 < m) (ht : m < 2^n) {U : Set (Fin m → Torus K (n+1))}
    (hu : Patch (torusRing K (n+1)) U) :
    Witness K (normalize F c m) (target K (n+1)) U ∧
    NoIdentity K (normalize F c m) (target K (n+1)) U true ∧
    (∀ y : Fin m → Torus K (n+1), ∑ i, normalize F c m (y i) ≠ target K (n+1)) ∧
    ∀ (x : Fin m → Torus K (n+1)) (q : Index (n+1)), matching q →
      (∑ i, normalize F c m (x i)) q = 1 := by
  have := torus_domain (K := K) (n := n+1)
  have hw := open_witness reg_normalize hm (torus_mem hs hm) hu
  refine ⟨hw,no_identity hw true,?_,fun x _ hq => anchor hs hm x hq⟩
  intro y he
  simp_rw [scale_normalize] at he
  exact ht.not_ge (toric_lower hs y _ he)

theorem ordinary_affine (hn : 2 ≤ n) (hm : 0 < m) :
    (m : K)⁻¹ • permanent K n ∈ affineSpan K
      (Set.range (ordinary (K := K) (σ := Grid n) (n := n))) :=
  (affine_iff hm).mpr (lifted_generated (by omega : 0 < n) image_products.ge
    (permanent_generated K n) _)

end PermExit4

