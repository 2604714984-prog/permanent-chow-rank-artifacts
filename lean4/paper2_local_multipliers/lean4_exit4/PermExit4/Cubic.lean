module
public import PermExit4.ExactDegree

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {K I : Type*} [Field K] [Fintype I]

/-- Original tensor axes are contracted in the order three, one, two. -/
theorem contraction_order (g : I → I → I → K)
    (sym : ∀ a b c, g a b c = g c a b) (u v w : I → K) :
    ∑ b, w b * ∑ a, v a * ∑ c, u c * g a b c =
      ∑ a, u a * ∑ b, v b * ∑ c, w c * g a b c := by
  simp only [mul_sum]
  conv_lhs =>
    arg 2; ext b; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [sym a b c]
  ring

theorem repeated_zero (q h g : K) (hq : h = q*(1-q)) (hg : g = (1-2*q)*h) :
    q*q*q+q*h+q*h+q*h+g-(q*q+h)-(q*q+h)-(q*q+h)+2*q = 0 := by
  rw [hg,hq]; ring

theorem pair_zero (q r h t g : K) (hq : h = q*(1-q)) (hg : g = (1-2*q)*t) :
    q*q*r+q*t+q*t+r*h+g-(q*r+t) = 0 := by
  rw [hg,hq]; ring

theorem triple_contraction (q u : I → K) (H : I → I → K) (G : I → I → I → K)
    (p : K) (hp : ∑ i, u i * q i = p) (hh : ∀ j, ∑ i, u i * H i j = 0)
    (hg : ∀ j k, ∑ i, u i * G i j k = 0) (j k : I) :
    ∑ i, u i * (q i*q j*q k + q i*H j k + q j*H i k + q k*H i j + G i j k) =
      p * (q j*q k + H j k) := by
  simp only [mul_add, sum_add_distrib, mul_left_comm (u _) (q j), mul_left_comm (u _) (q k)]
  have e1 : ∑ i, u i * (q i*q j*q k) = p*q j*q k := by
    rw [← hp,sum_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ i, u i * (q i*H j k) = p*H j k := by
    rw [← hp,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [e1,e2,← mul_sum,← mul_sum, hh, hh,hg]
  ring

variable {Y V : Type*} [AddCommGroup V] [Module K V]

theorem full_read (φ : Y → V) (P : V) (l : V →ₗ[K] K) (ht : l P = 0)
    (y : Fin 3 → Y) (hn : ∑ i, l (φ (y i)) ≠ 0) :
    let H := (∑ i, l (φ (y i)))⁻¹ • l
    H (residual φ P y) = 1 := by
  simp [residual,ht,hn]

theorem integer_fiber (w b : I → ℤ) (D d : ℤ) (hD : D ≠ 0) (hd : d ≠ 0)
    (he : ∑ i, w i * b i = 0) :
    ∑ i, ((w i : ℚ)/(6*D)) * ((b i : ℚ)/d) = 0 := by
  have hz : (6 : ℚ)*D*d ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hD)) (Int.cast_ne_zero.mpr hd)
  apply mul_right_cancel₀ hz
  rw [zero_mul,sum_mul]
  have h1 : ∑ i, (w i : ℚ)*b i = 0 := by exact_mod_cast he
  refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
  have hD' := Int.cast_ne_zero (α := ℚ) |>.mpr hD
  have hd' := Int.cast_ne_zero (α := ℚ) |>.mpr hd
  field_simp

end PermExit4

