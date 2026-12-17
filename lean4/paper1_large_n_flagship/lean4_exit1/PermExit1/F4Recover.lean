module

public import PermExit1.F4Column

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def Rectangles (o : Bool) (F : Poly K n) :=
  ∀ j k, j ≠ k → ∀ a b,
    pderiv (pos o b k) (pderiv (pos o a j) F) =
      pderiv (pos o a k) (pderiv (pos o b j) F)

def RowPairs (o : Bool) (d : Fin n → Kˣ) (F : Poly K n) :=
  ∀ j k, j ≠ k → ∀ a b,
    ((d b : K)^2) • pderiv (pos o a k) (pderiv (pos o a j) F) =
      ((d a : K)^2) • pderiv (pos o b k) (pderiv (pos o b j) F)

def Legal (o : Bool) (d : Fin n → Kˣ) (F : Poly K n) :=
  SameColumn o F ∧ Rectangles o F ∧ RowPairs o d F

theorem derivative_slots (P : Parent K n) (o : Bool) {π : Equiv.Perm (Fin n)}
    (hp : OneColumn o P π) (a j : Fin n) (S : Finset (Fin n)) :
    pderiv (pos o a j) (subprod P S).val =
    if π j ∈ S then P (π j) (pos o a j) • (subprod P (S.erase (π j))).val else 0 := by
  rw [subprod_derivative]
  have he (t) (ht : t ≠ π j) : P t (pos o a j) = 0 := by
    obtain ⟨k,rfl⟩ := π.surjective t
    exact hp k j (fun e => ht (congrArg π e)) a
  split
  · rename_i h; exact sum_eq_single_of_mem _ h fun t _ ht => by rw [he t ht,zero_smul]
  · rename_i h; exact sum_eq_zero fun t ht => by
      rw [he t (fun e => h (e ▸ ht)),zero_smul]

theorem second_slots (P : Parent K n) (o : Bool) {π : Equiv.Perm (Fin n)}
    (hp : OneColumn o P π) (a b j k : Fin n) :
    pderiv (pos o b k) (pderiv (pos o a j) (term P).val) =
      if k = j then 0 else
      (P (π j) (pos o a j) * P (π k) (pos o b k)) •
        (subprod P ((univ.erase (π j)).erase (π k))).val := by
  change pderiv _ (pderiv _ (subprod P univ).val) = _
  rw [derivative_slots P o hp,ite_eq_left (mem_univ _)]
  simp only [← Derivation.coeFn_coe,map_smul]
  change _ • pderiv _ (subprod P _).val = _
  rw [derivative_slots P o hp]
  by_cases h : k = j <;> simp [h,smul_smul]

theorem sign_legal (s : SigmaN n) (o : Bool) (d : Fin n → Kˣ) :
    Legal o d (signTerm s d o).val := by
  have hp : OneColumn o (signParent s d o) (Equiv.refl _) :=
    fun j k h a => by simp [h.symm]
  unfold signTerm
  refine ⟨fun j a b => ?_,fun j k h a b => ?_,fun j k h a b => ?_⟩
  · rw [second_slots _ _ hp,ite_eq_left rfl]
  · simp only [second_slots _ _ hp,Equiv.refl_apply,sign_entry,↓reduceIte,h.symm,mul_comm]
  · simp only [second_slots _ _ hp,Equiv.refl_apply,sign_entry,↓reduceIte,h.symm,smul_smul]
    congr 1
    rw [mul_mul_mul_comm (d a : K),mul_mul_mul_comm (d b : K) (rowSign K s b),
      rowSign_sq,rowSign_sq]
    ring

def Aligned (v : Fin n → Fin n → K) (d : Fin n → Kˣ) :=
  (∀ j k, j ≠ k → ∀ a b, v j a * v k b = v j b * v k a) ∧
  (∀ j k, j ≠ k → ∀ a b, (d b : K)^2 * (v j a * v k a) = (d a : K)^2 * (v j b * v k b))

theorem read_pairs (P : Parent K n) (nz : ∀ t, P t ≠ 0) (o : Bool) {π : Equiv.Perm (Fin n)}
    (hp : OneColumn o P π) (d : Fin n → Kˣ) (h : Legal o d (term P).val) :
    Aligned (fun j a => P (π j) (pos o a j)) d := by
  have ne (j k) : (subprod P ((univ.erase (π j)).erase (π k))).val ≠ 0 := by
    simp [subprod,prod_ne_zero_iff,nz]
  constructor
  · intro j k jk a b
    have he := h.2.1 j k jk a b
    rw [second_slots _ _ hp,second_slots _ _ hp,ite_eq_right jk.symm,ite_eq_right jk.symm] at he
    exact smul_left_injective K (ne j k) he
  · intro j k jk a b
    have he := h.2.2 j k jk a b
    rw [second_slots _ _ hp,second_slots _ _ hp,ite_eq_right jk.symm,ite_eq_right jk.symm,
      smul_smul,smul_smul] at he
    exact smul_left_injective K (ne j k) he

theorem sign_vector (v : Fin n → Fin n → K) (d : Fin n → Kˣ) (n3 : 3 ≤ n)
    (nz : ∀ j, ∃ a, v j a ≠ 0) (h : Aligned v d) :
    ∃ s : SigmaN n, ∃ u : Fin n → Kˣ, ∀ j a, v j a = (u j : K) * ((d a : K) * rowSign K s a) := by
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨k,hk,_⟩ := F4_T.T.spare n3 z z
  obtain ⟨r,hr⟩ := nz z
  have cr (j l a b) : v j a * v l b = v j b * v l a := by
    by_cases eq : j = l
    · rw [eq,mul_comm]
    exact h.1 j l eq a b
  have nn (j) : v j r ≠ 0 := by
    obtain ⟨a,ha⟩ := nz j
    intro he
    exact mul_ne_zero hr ha ((cr z j r a).trans (by rw [he,mul_zero]))
  have all (j a) : v j a ≠ 0 := by
    have hza : v z a ≠ 0 := by
      intro he
      exact mul_ne_zero (pow_ne_zero _ (d a).ne_zero) (mul_ne_zero hr (nn k))
        ((h.2 z k hk.symm r a).trans (by rw [he,zero_mul,mul_zero]))
    intro he
    exact mul_ne_zero hza (nn j) ((cr z j a r).trans (by rw [he,mul_zero]))
  let u (j) := Units.mk0 (v j z / (d z : K)) (div_ne_zero (all j z) (d z).ne_zero)
  let q (a) := v z a / ((u z : K) * (d a : K))
  have hv (j a) : v j a = (u j : K) * ((d a : K) * q a) := by
    simp only [q,u,Units.val_mk0]
    have := all z z
    field_simp
    linear_combination cr j z a z
  have hq (a) : q a ^ 2 = 1 := by
    have he := h.2 z k hk.symm a z
    rw [hv z a,hv k a] at he
    have hu (j) : v j z = (u j : K) * (d z : K) := (div_mul_cancel₀ _ (d z).ne_zero).symm
    rw [hu z,hu k] at he
    apply mul_left_cancel₀ (show (d z : K)^2 * (u z : K) * (u k : K) * (d a : K)^2 ≠ 0 by simp)
    linear_combination he
  have hz : q z = 1 := by
    unfold q u
    simp [div_mul_cancel₀ _ (d z).ne_zero,all]
  classical
  let s : SigmaN n := ⟨fun a => decide (q a = 1),fun a ha => by
    rw [show a = z from Fin.ext ha];simp [hz]⟩
  refine ⟨s,u,fun j a => ?_⟩
  rw [hv]
  have hs : rowSign K s a = q a := by
    rcases sq_eq_one_iff.mp (hq a) with ha|ha <;> simp [rowSign,s,ha]; intro he; exact he.symm
  rw [hs]

end PermExit1.F4_0
