module

public import PermExit1.SharedCore

/-!
# Square-zero coordinates

The ambient functions retain their usual module structure. We give convolution its
own name so that pointwise multiplication can never stand for operator composition.
-/

@[expose] public section
noncomputable section
namespace PermExit1

open Finset Module

universe u v

abbrev Sq (K : Type u) (I : Type v) := Finset I → K
abbrev Layer (K : Type u) (I : Type v) (j : ℕ) := Sub I j → K

theorem layer_finrank (K : Type u) [Field K] (n j : ℕ) :
    finrank K (Layer K (Fin n) j) = n.choose j := by
  simp [Layer, Sub]

variable {K : Type u} [Field K] {I : Type v} {j k n : ℕ}

/-- Extension by zero to all subsets. -/
def embedLayer : Layer K I j →ₗ[K] Sq K I where
  toFun u S := if h : S.card = j then u ⟨S, h⟩ else 0
  map_add' u v := by funext S; by_cases h : S.card = j <;> simp [h]
  map_smul' a u := by funext S; by_cases h : S.card = j <;> simp [h]

theorem embedLayer_apply (u : Layer K I j) (S : Finset I) :
    embedLayer u S = if h : S.card = j then u ⟨S, h⟩ else 0 := rfl

@[simp] theorem embedLayer_sub (u : Layer K I j) (S : Sub I j) :
    embedLayer u S.val = u S := dite_eq_left S.property

theorem embedLayer_ne (u : Layer K I j) (S : Finset I) (h : S.card ≠ j) :
    embedLayer u S = 0 := dite_eq_right h

theorem embedLayer_injective : Function.Injective (embedLayer (K := K) (I := I) (j := j)) := by
  intro x y e
  funext S
  simpa only [embedLayer_sub] using congrFun e S.val

section Convolution

variable [DecidableEq I]

/-- Coordinate vector indexed by `S`. The empty subset gives the multiplicative unit. -/
def unit (K : Type u) [Field K] (S : Finset I) : Sq K I :=
  fun T ↦ if T = S then 1 else 0

def mulBasis (K : Type u) [Field K] (S T : Finset I) : Sq K I :=
  if Disjoint S T then unit K (S ∪ T) else 0

/-- Multiplication in the square-zero algebra, as a bilinear operation. -/
def sqMul : Sq K I →ₗ[K] Sq K I →ₗ[K] Sq K I :=
  LinearMap.mk₂ K (fun u v S ↦ ∑ T ∈ S.powerset, u T * v (S \ T))
    (by intros; funext S; simp [add_mul, sum_add_distrib])
    (by intros; funext S; simp [mul_assoc, mul_sum])
    (by intros; funext S; simp [mul_add, sum_add_distrib])
    (by intros; funext S; simp [mul_left_comm, mul_sum])

theorem sqMul_apply (u v : Sq K I) (S : Finset I) :
    sqMul u v S = ∑ T ∈ S.powerset, u T * v (S \ T) := rfl

theorem sqMul_unit_apply (S : Finset I) (v : Sq K I) (U : Finset I) :
    sqMul (unit K S) v U = if S ⊆ U then v (U \ S) else 0 := by
  simp [sqMul_apply, unit, ite_mul]

theorem sqMul_basis (S T : Finset I) :
    sqMul (unit K S) (unit K T) = mulBasis K S T := by
  funext U
  rw [sqMul_unit_apply]
  by_cases hs : S ⊆ U
  · rw [ite_eq_left hs]
    by_cases he : U \ S = T
    · subst T
      simp [mulBasis, unit, disjoint_sdiff_self_right, union_sdiff_of_subset hs]
    · simp only [mulBasis, unit, ite_eq_right he]
      split
      next h =>
        have hne : U ≠ S ∪ T := by
          intro e
          exact he (e ▸ union_sdiff_cancel_left h)
        simp [unit, hne]
      next => rfl
  · have hne : U ≠ S ∪ T := by
      intro e
      exact hs (e ▸ subset_union_left)
    rw [ite_eq_right hs]
    unfold mulBasis
    split <;> simp [unit, hne]

theorem sqMul_one (v : Sq K I) : sqMul (unit K ∅) v = v := by
  funext U
  simp [sqMul_unit_apply]

theorem sqMul_singleton (u v : Sq K I) (hu : ∀ S : Finset I, S.card ≠ 1 → u S = 0)
    (S : Finset I) : sqMul u v S = ∑ t ∈ S, u {t} * v (S.erase t) := by
  rw [sqMul_apply, ← sum_filter_of_ne (p := fun T : Finset I ↦ T.card = 1)
    (by intro T _ h; by_contra hn; simp [hu T hn] at h)]
  symm
  apply sum_bij (fun t _ ↦ ({t} : Finset I))
  · intro t ht
    simp [ht]
  · intro t _ s _ h
    simpa using h
  · intro T h
    obtain ⟨hsub, hc⟩ := mem_filter.mp h
    obtain ⟨t, rfl⟩ := card_eq_one.mp hc
    exact ⟨t, by simpa using hsub, rfl⟩
  · intro t _
    rw [sdiff_singleton_eq_erase]

variable [Fintype I]

theorem sq_expand (u : Sq K I) : u = ∑ S, u S • unit K S := by
  funext T
  simp [unit, mul_ite]

theorem sqMul_comm (u v : Sq K I) : sqMul u v = sqMul v u := by
  have h (S T : Finset I) : mulBasis K S T = mulBasis K T S := by
    simp only [mulBasis, disjoint_comm, union_comm]
  rw [sq_expand u, sq_expand v]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sqMul_basis, smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro T _
  rw [h, smul_comm]

theorem sqMul_assoc (u v w : Sq K I) :
    sqMul (sqMul u v) w = sqMul u (sqMul v w) := by
  have h (S T U : Finset I) :
      sqMul (mulBasis K S T) (unit K U) = sqMul (unit K S) (mulBasis K T U) := by
    by_cases hst : Disjoint S T <;> by_cases htu : Disjoint T U <;>
      simp [mulBasis, hst, htu, sqMul_basis, union_assoc]
  rw [sq_expand u, sq_expand v, sq_expand w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, sqMul_basis, h]

theorem sqMul_right_one (u : Sq K I) : sqMul u (unit K ∅) = u := by
  rw [sqMul_comm, sqMul_one]

end Convolution

section Grading

variable [DecidableEq I]

def layerMul : Layer K I j →ₗ[K] Layer K I k →ₗ[K] Layer K I (j+k) :=
  LinearMap.mk₂ K (fun u v S ↦ sqMul (embedLayer u) (embedLayer v) S.val)
    (by intros; funext S; simp)
    (by intros; funext S; simp)
    (by intros; funext S; simp)
    (by intros; funext S; simp)

theorem embedLayer_layerMul (u : Layer K I j) (v : Layer K I k) :
    embedLayer (layerMul u v) = sqMul (embedLayer u) (embedLayer v) := by
  funext S
  by_cases h : S.card = j+k
  · rw [embedLayer_apply, dite_eq_left h]
    rfl
  rw [embedLayer_ne _ _ h, sqMul_apply]
  symm
  apply sum_eq_zero
  intro T hT
  by_cases ht : T.card = j
  · have hc := card_sdiff_of_subset (mem_powerset.mp hT)
    have hle := card_le_card (mem_powerset.mp hT)
    rw [embedLayer_ne v _ (by omega), mul_zero]
  · rw [embedLayer_ne u _ ht, zero_mul]

theorem mul_assoc_comm_one [Fintype I] (u v w : Sq K I)
    (a : Layer K I j) (b : Layer K I k) :
    sqMul (sqMul u v) w = sqMul u (sqMul v w) ∧
    sqMul u v = sqMul v u ∧ sqMul (unit K ∅) u = u ∧ sqMul u (unit K ∅) = u ∧
    embedLayer (layerMul a b) = sqMul (embedLayer a) (embedLayer b) :=
  ⟨sqMul_assoc u v w, sqMul_comm u v, sqMul_one u, sqMul_right_one u, embedLayer_layerMul a b⟩

end Grading

/-- Complementary indexing in the two full layers. -/
def complement (hj : j ≤ n) : Sub (Fin n) j ≃ Sub (Fin n) (n-j) where
  toFun S := ⟨S.valᶜ, by simp [card_compl, S.property]⟩
  invFun S := ⟨S.valᶜ, by simp [card_compl, S.property, Nat.sub_sub_self hj]⟩
  left_inv S := Subtype.ext (compl_compl _)
  right_inv S := Subtype.ext (compl_compl _)

def top (hj : j ≤ n) : Layer K (Fin n) j →ₗ[K] Dual K (Layer K (Fin n) (n-j)) :=
  LinearMap.mk₂ K (fun u v ↦ ∑ S, u S * v (complement hj S))
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_assoc, mul_sum])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_left_comm, mul_sum])

theorem top_apply (hj : j ≤ n) (u : Layer K (Fin n) j) (v : Layer K (Fin n) (n-j)) :
    top hj u v = ∑ S, u S * v (complement hj S) := rfl

theorem top_eq_mul (hj : j ≤ n) (u : Layer K (Fin n) j) (v : Layer K (Fin n) (n-j)) :
    top hj u v = sqMul (embedLayer u) (embedLayer v) univ := by
  rw [sqMul_apply, powerset_univ]
  rw [← sum_filter_of_ne (p := fun S : Finset (Fin n) ↦ S.card = j)
    (by intro S _ h; by_contra hn; simp [embedLayer_ne u S hn] at h)]
  rw [sum_subtype _ (p := fun S : Finset (Fin n) ↦ S.card = j) (by simp), top_apply]
  apply sum_congr rfl
  intro S _
  change _ = embedLayer u S.val * embedLayer v (complement hj S).val
  rw [embedLayer_sub, embedLayer_sub]

theorem top_single (hj : j ≤ n) (u : Layer K (Fin n) j) (S : Sub (Fin n) j) :
    top hj u (Pi.single (complement hj S) 1) = u S := by
  simp [top_apply, Pi.single_apply, mul_ite]

theorem top_equiv (K : Type u) [Field K] (hj : j ≤ n) :
    ∃ e : Layer K (Fin n) j ≃ₗ[K] Dual K (Layer K (Fin n) (n-j)), e.toLinearMap = top hj := by
  have hi : Function.Injective (top (K := K) hj) := by
    intro u v h
    funext S
    rw [← top_single hj u S, h, top_single]
  have hd : finrank K (Layer K (Fin n) j) = finrank K (Dual K (Layer K (Fin n) (n-j))) := by
    rw [Subspace.dual_finrank_eq, layer_finrank, layer_finrank, Nat.choose_symm hj]
  exact ⟨LinearEquiv.ofBijective _ ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩, rfl⟩

end PermExit1
