module
public import PermAllN.Physical
public import Mathlib.Algebra.CharZero.Infinite

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Block Filter
variable {K : Type*} [Field K] {n : ℕ}

def scale (d : Fin n → K) : Endo K (SetN n) where
  toFun x S := (∏ i ∈ S, d i) * x S
  map_add' := by intros; funext; simp [mul_add]
  map_smul' := by intros; funext; simp [mul_left_comm]

theorem scale_sq (d : Fin n → K) (x y : Sq K (Fin n)) :
    scale d (sqMul x y) = sqMul (scale d x) (scale d y) := by
  funext S
  change (∏ i ∈ S, d i) * sqMul x y S = _
  rw [sqMul_apply,sqMul_apply,mul_sum]
  refine sum_congr rfl fun T ht => ?_
  change _ = ((∏ i ∈ T, d i) * x T) * ((∏ i ∈ S \ T, d i) * y (S \ T))
  rw [mul_mul_mul_comm, mul_comm (∏ i ∈ T, d i), prod_sdiff (mem_powerset.mp ht)]

theorem scale_unit (d : Fin n → K) (i : Fin n) :
    scale d (unit K {i}) = d i • unit K {i} := by
  funext S
  by_cases h : S = {i} <;> simp [scale,unit,h]

theorem scale_assemble (d : Fin n → K) (B : Fin n → Fin n → K) :
    scale d (assemble B) = assemble (fun i j => d i * d j * B i j) := by
  simp only [assemble,map_sum,map_smul,scale_sq,scale_unit,LinearMap.smul_apply,smul_smul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring_nf

theorem Good.reflect {d : Fin n → K} (hd : ∀ i, d i ≠ 0) {q : Sq K (Fin n)}
    (h : Good (scale d q)) : Good q := by
  intro k hk
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  let y : Layer K (Fin n) k := fun S => (∏ i ∈ S.val, d i) * x S
  have he : embedLayer y = scale d (embedLayer x) := by
    funext S
    by_cases hz : S.card = k
    · simp [y,scale,embedLayer_apply,hz]
    · simp [scale,embedLayer_ne _ _ hz]
  have hz : y = 0 := by
    apply h _ hk
    rw [map_zero]
    change sqMul (scale d q) (embedLayer y) = 0
    rw [he, ← scale_sq, show sqMul q (embedLayer x) = 0 from hx, map_zero]
  funext S
  exact (mul_eq_zero.mp (show (∏ i ∈ S.val, d i) * x S = 0 from congrFun hz S)).resolve_left
    (prod_ne_zero_iff.mpr fun i _ => hd i)

theorem reg_assemble (B : K → Fin n → Fin n → K) (h : ∀ i j, Reg fun t => B t i j)
    (S : SetN n) : Reg fun t => assemble (B t) S := by
  simp only [assemble, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Reg.sum _ _ fun i => Reg.sum _ _ fun j => (h i j).mul (Reg.const _)

theorem reg_read (L : K → Parent K n) (A : K → Coeff K n)
    (hl : ∀ i e, Reg fun t => L t i e) (ha : ∀ e f, Reg fun t => A t e f)
    (S : SetN n) : Reg fun t => slotMap (L t) (phys (A t)).val S := by
  simp_rw [read_eq]
  apply reg_assemble (fun t => kernel (L t) (A t))
  intro i j
  exact Reg.sum _ _ fun e => Reg.sum _ _ fun f =>
    (ha e f).mul ((hl i e).mul (hl j f))

theorem choose_param [CharZero K] (q : K → Sq K (Fin n)) (hr : ∀ S, Reg fun t => q t S)
    (h : Good (q 0)) : ∃ t : K, t ≠ 0 ∧ Good (q t) :=
  ((Reg.param.eventually (one_ne_zero : (1:K) ≠ 0)).and (good_open q hr 0 h)).exists

end PermAllN
