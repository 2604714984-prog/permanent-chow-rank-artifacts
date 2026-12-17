module
public import PermAllN.Wave93B.Inside

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {Y O : Submodule K (V K n)} {x y : V K n} {l : Fin n}

abbrev E (K : Type*) [Field K] (i j : Fin n) := z K i ⋄ z K j

theorem E_dist (h : i ≠ j) : E K i j = unit K {i,j} := by
  rw [E,z,z,sqMul_basis,mulBasis,ite_eq_left (by simp [h]),singleton_union]
theorem E_same : E K i i = 0 := by simp [E,z,sqMul_basis,mulBasis]

theorem no_hit (x : V K n) {S : Face n} (h : i ∉ S ∨ j ∉ S) : (x ⋄ E K i j) S = 0 := by
  by_cases he : i=j
  · subst j;rw [E_same,map_zero];rfl
  rw [E_dist he,sqMul_comm,sqMul_unit_apply]
  apply ite_eq_right
  intro hs
  exact h.elim (fun hi => hi (hs (by simp))) (fun hj => hj (hs (by simp)))

theorem pure_zero (ht : t ∉ B) (hx : Supported t B 2 x) (hy : Supported t B 2 y) :
    x ⋄ y = 0 := by
  funext S
  rw [sqMul_apply]
  apply sum_eq_zero
  intro T _
  by_contra he
  have ha := (supported_face (by decide) ht hx (left_ne_zero_of_mul he)).2.1
  have hb := (supported_face (by decide) ht hy (right_ne_zero_of_mul he)).2.1
  exact (mem_sdiff.mp hb).2 ha

theorem pure_step (ht : t ∉ B) (hx : Supported t B 2 x) (hi : i ∈ B) (hj : j ∈ B) :
    Supported t B 4 (x ⋄ E K i j) := by
  by_cases h : i=j
  · subst j;rw [E_same,map_zero];intro S h;exact (h rfl).elim
  rw [E_dist h]
  exact prod_free ht hx (insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩) (by simp [h])

theorem lead_delta (ht : t ∉ B) (hx : Supported t B 2 x) (a b : K) :
    x ⋄ ((z K i + a • z K t) ⋄ (z K j + b • z K t)) = x ⋄ E K i j := by
  rw [← sqMul_assoc,offset_prod ht hx rfl,sqMul_comm x,sqMul_assoc,offset_prod ht hx rfl,
    ← sqMul_assoc,sqMul_comm (z K i) x,sqMul_assoc]

theorem transfer_delta (ht : t ∉ B) (hx : Supported t B 2 x) (hy : Supported t B 2 y)
    (a b c d : K) :
    let u := (z K i + a • z K t) ⋄ (z K j + b • z K t)
    let v := (z K k + c • z K t) ⋄ (z K l + d • z K t)
    (u-x) ⋄ (v-y) = u ⋄ v - (x ⋄ E K k l + y ⋄ E K i j) := by
  intro u v
  rw [map_sub sqMul,LinearMap.sub_apply,map_sub,map_sub,pure_zero ht hx hy,sub_zero,
    sqMul_comm u y]
  unfold u v
  rw [lead_delta ht hx,lead_delta ht hy]
  abel

theorem exchange (ht : t ∉ B) (hc : PairingIn Y Y O)
    (c : Fin n → K) (D : Fin n → Fin n → V K n)
    (hp : ∀ i j, Supported t B 2 (D i j))
    (hq : ∀ i j, (z K i + c i • z K t) ⋄ (z K j + c j • z K t) - D i j ∈ Y)
    (i j k l : Fin n) :
    D i j ⋄ E K k l + D k l ⋄ E K i j -
      (D i k ⋄ E K j l + D j l ⋄ E K i k) ∈ O := by
  have a := O.sub_mem (hc _ (hq i k) _ (hq j l)) (hc _ (hq i j) _ (hq k l))
  rw [transfer_delta (i:=i) (j:=j) (k:=k) (l:=l) ht (hp i j) (hp k l) (c i) (c j) (c k) (c l),
    transfer_delta (i:=i) (j:=k) (k:=j) (l:=l) ht (hp i k) (hp j l) (c i) (c k) (c j) (c l)] at a
  have aux (u v x y : V K n) : (u ⋄ x) ⋄ (v ⋄ y) = (u ⋄ v) ⋄ (x ⋄ y) := by
    rw [← sqMul_assoc,← sqMul_assoc,sqMul_assoc u x v,sqMul_comm x v,← sqMul_assoc]
  rw [aux _ (z K j + _) (z K k + _) _,sub_sub_sub_cancel_left] at a
  exact a

theorem Y_lifts (hy : piv Y = good t B 2) (hh : ∀ x ∈ Y, Homog 2 x)
    (f : Fin n → K) :
    ∃ D : Fin n → Fin n → V K n, (∀ i j, Supported t B 2 (D i j)) ∧
    ∀ i j, (z K i + f i • z K t) ⋄ (z K j + f j • z K t) - D i j ∈ Y := by
  have h (i) := hom1_of_offset (i:=i) (t:=t) (c:=f i) rfl
  choose D hp hq using fun i j => split_off (le_of_eq hy.symm) hh ((h i).prod (h j))
  exact ⟨D,hp,hq⟩

end Star

end PermAllN.Wave93B

