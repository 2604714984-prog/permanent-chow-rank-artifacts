module
public import PermExit4.ChowAndToric
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

def replaceRow (i j : Fin n) : Route n := update id j i

theorem replaced_ratio (a : Scale K n) (i j : Fin n) :
    ratio a (replaceRow i j) = a i / a j := by
  have he : (fun k => a (replaceRow i j k)) = update a j (a i) := by
    funext k
    by_cases h : k = j <;> simp [replaceRow,h]
  unfold ratio
  rw [he,prod_update_of_mem (mem_univ j),← mul_prod_erase univ a (mem_univ j),
    sdiff_singleton_eq_erase, mul_div_mul_right_eq_div]

theorem replaced_match (i j : Fin n) : matching (replaceRow i j,id) ↔ i = j := by
  constructor
  · intro h
    by_contra hn
    exact hn (h.1.injective (show replaceRow i j i = replaceRow i j j by simp [replaceRow,hn]))
  · rintro rfl
    have e : replaceRow i i = id := by ext k; by_cases h : k = i <;> simp [replaceRow,h]
    rw [e]
    exact ⟨bijective_id,bijective_id⟩

variable {F : Coeff K n} {c : K}

def readMinor (F : Coeff K n) (c : K) (e : Fin (m+1) ↪ Fin n) :
    Coeff K n →ₗ[K] Matrix (Fin (m+1)) (Fin (m+1)) K where
  toFun Z := Matrix.of fun i j => (c / F (replaceRow (e i) (e j),id)) * Z (replaceRow (e i) (e j),id)
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

theorem minor_target (hs : supported F c) (e : Fin (m+1) ↪ Fin n) :
    readMinor F c e (target K n) = 1 := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [readMinor,target,replaced_match,hs.2.1 _ ((replaced_match (e i) (e i)).mpr rfl),hs.1]
  · simp [readMinor,target,replaced_match,h]

theorem minor_zero (hs : supported F c) (e : Fin (m+1) ↪ Fin n)
    (x : Fin m → Torus K n) (l : Fin m → K) :
    (readMinor F c e (∑ i, scaleWord F (x i) (l i))).det = 0 := by
  let A : Matrix (Fin (m+1)) (Fin m) K := Matrix.of fun i k =>
    c * l k * (↑(∏ j, (x k).1 j) : K) * (↑(∏ j, (x k).2 j) : K) * ↑((x k).1 (e i))
  let B : Matrix (Fin m) (Fin (m+1)) K := Matrix.of fun k j => (↑((x k).1 (e j)) : K)⁻¹
  have eq : readMinor F c e (∑ i, scaleWord F (x i) (l i)) = A * B := by
    ext i j
    simp only [readMinor,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
      Finset.sum_apply,mul_sum,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    let r := replaceRow (e i) (e j)
    have h : (∏ t, (x k).1 (r t)) = ((x k).1 (e i) / (x k).1 (e j)) * ∏ t, (x k).1 t :=
      div_eq_iff_eq_mul.mp (replaced_ratio _ _ _)
    have hn := hs.2.2 r
    change c / F (r,id) * (l k * F (r,id) * ↑(∏ t, (x k).1 (r t)) * ↑(∏ t, (x k).2 t)) = _
    rw [h]
    simp only [A,B,Matrix.of_apply,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val]
    linear_combination (c * l k * (↑(∏ j, (x k).1 j) : K) * (↑(∏ j, (x k).2 j) : K) *
      ↑((x k).1 (e i)) * (↑((x k).1 (e j)) : K)⁻¹) * mul_inv_cancel₀ hn
  rw [eq]
  by_contra hn
  have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin,Fintype.card_fin] at hr
  omega

theorem degree_product {I Z : Type*} [CommRing Z] [Module K Z] (s : Finset I)
    (f : I → Z →ₗ[K] K) (a : Z) :
    (fun z => ∏ i ∈ s, f i (a+z)) ∈ polynomials K Z s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (poly_const (Z := Z) 0 (1 : K))
  | insert i s hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    simpa only [map_add,add_comm (f i a)] using poly_mul (f i) (f i a) ih

theorem minor_certificate (hs : supported F c) (hm : m+1 ≤ n) :
    ∃ Q ∈ polynomials K (Coeff K n) (m+1), Q 0 = 0 ∧
      (∀ x : Fin m → Torus K n, ∀ l : Fin m → K,
        Q (∑ i, scaleWord F (x i) (l i) - target K n) = 1) ∧
      ∀ t : K, Q (t • target K n) = 1 - (1+t)^(m+1) := by
  let e : Fin (m+1) ↪ Fin n := Fin.castLEEmb hm
  let D := readMinor F c e
  let P := target K n
  have he : D P = 1 := minor_target hs e
  refine ⟨fun r => 1 - (D (P+r)).det,?_,by simp [he],?_,?_⟩
  · apply (polynomials K _ (m+1)).sub_mem (poly_const _ 1)
    simp_rw [Matrix.det_apply']
    let L := fun i j : Fin (m+1) =>
      (LinearMap.proj j : (Fin (m+1) → K) →ₗ[K] K).comp
        ((LinearMap.proj i : Matrix (Fin (m+1)) (Fin (m+1)) K →ₗ[K] (Fin (m+1) → K)).comp D)
    have h (p : Equiv.Perm (Fin (m+1))) := degree_product univ (fun i => L (p i) i) P
    simp only [card_univ,Fintype.card_fin] at h
    have hh := (polynomials K (Coeff K n) (m+1)).sum_mem (t := univ)
      (fun p _ => Submodule.smul_mem _ ((Equiv.Perm.sign p : ℤ) : K) (h p))
    convert hh using 1
    funext r
    rw [Finset.sum_apply]
    rfl
  · intro x l
    simp only [P,D,add_sub_cancel,minor_zero hs,sub_zero]
  · intro t
    change 1 - (D (P+t • P)).det = _
    rw [map_add,map_smul,he,show (1 : Matrix (Fin (m+1)) (Fin (m+1)) K) + t • 1 = (1+t) • (1 : Matrix (Fin (m+1)) (Fin (m+1)) K) by rw [add_smul, one_smul],Matrix.det_smul,Matrix.det_one,
      Fintype.card_fin,mul_one]

end PermExit4

