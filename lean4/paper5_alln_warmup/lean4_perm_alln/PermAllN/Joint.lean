module
public import PermAllN.Common

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open MvPolynomial
variable {K I : Type*} [Field K] {n : ℕ}

/-- This test and delete_zero use the same criterion. -/
theorem parent_ne (c : K) (L : Parent K n) :
    c • term L ≠ 0 ↔ c ≠ 0 ∧ ∀ t, L t ≠ 0 := by
  rw [← nonzeroProduct, smul_ne_zero_iff]

def coeval (c : K) (L : Parent K n) : Sq K (Fin n) →ₗ[K] Poly K n where
  toFun x := c • ∑ S, x S • (subprod L Sᶜ).val
  map_add' x y := by simp [add_smul,sum_add_distrib,smul_add]
  map_smul' a x := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_assoc, Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm c a _

theorem evaluation [CharZero K] (c : K) (L : Parent K n) (D : Poly K n) :
    act D (c • (term L).val) = coeval c L (slotMap L D) := by
  have he : act D (term L).val = ∑ S, slotMap L D S • (subprod L Sᶜ).val := by
    apply Board.tests_ext
    intro β
    rw [← act_mul,mul_comm,← show slotMap L (D * monomial β 1) univ =
      constantCoeff (act (D * monomial β 1) (term L).val) from rfl,slotMap_mul,
      sqMul_apply,powerset_univ]
    simp only [map_sum,map_smul,constantCoeff_smul,smul_eq_mul]
    rfl
  rw [map_smul,he]
  rfl

abbrev Ambient (K I : Type*) (n k : ℕ) := I → Layer K (Fin n) k

def joint (L : I → Parent K n) (k : ℕ) : Op K n k →ₗ[K] Ambient K I n k where
  toFun D a S := slotMap (L a) D.val S.val
  map_add' := by intros; funext a S; simp
  map_smul' := by intros; funext a S; simp

abbrev width (L : I → Parent K n) (k : ℕ) := rk (joint L k)

theorem embed_joint (L : I → Parent K n) {k : ℕ} (D : Op K n k) (a : I) :
    embedLayer (joint L k D a) = slotMap (L a) D.val := by
  funext S
  by_cases h : S.card = k
  · rw [embedLayer_apply,dite_eq_left h]; rfl
  rw [embedLayer_ne _ _ h,slotMap_support _ _ _ h]

theorem true_kernel [CharZero K] [Fintype I] {w : I → K} {L : I → Parent K n}
    (h : TrueTable w L) (k : ℕ) : ker (joint L k) ≤ ker (Board.polar K n k) := by
  intro D hD
  change joint L k D = 0 at hD
  change act D.val (target K n).val = 0
  rw [← show PermExit1.eval w L = target K n from h]
  simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower,map_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [evaluation,← embed_joint L D a,hD,Pi.zero_apply,map_zero,map_zero]

theorem polar_rank (K : Type*) [Field K] [CharZero K] (n k : ℕ) :
    rk (Board.polar K n k) = n.choose k ^ 2 := by
  rw [rk, (Board.coords K n k).finrank_eq, Module.finrank_pi, Board.card_at]

theorem true_width [CharZero K] [Fintype I] {w : I → K} {L : I → Parent K n}
    (h : TrueTable w L) (k : ℕ) :
    finrank K (LinearMap.range ((joint L k).domRestrict (ker (Board.polar K n k)))) + n.choose k ^ 2 = width L k := by
  rw [← polar_rank K]
  exact quotient_rank _ _ (true_kernel h k)

theorem width_lower [CharZero K] [Fintype I] {w : I → K} {L : I → Parent K n}
    (h : TrueTable w L) (k : ℕ) : n.choose k ^ 2 ≤ width L k := by
  rw [← true_width h]
  exact Nat.le_add_left _ _

theorem ambient_dim (K I : Type*) [Field K] [Fintype I] (n k : ℕ) :
    finrank K (Ambient K I n k) = Fintype.card I * n.choose k := by
  rw [Module.finrank_pi_fintype]
  simp

theorem width_cap [Fintype I] (L : I → Parent K n) (k : ℕ) :
    width L k ≤ Fintype.card I * n.choose k :=
  (LinearMap.range (joint L k)).finrank_le.trans_eq (ambient_dim K I n k)

end PermAllN
