module
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

noncomputable section
namespace PermPaper4Barriers.Cubic
@[expose] public section
variable {R K : Type} [Field K] [CommRing R] [Algebra K R]

structure Tri (K R : Type) [Field K] [CommRing R] [Algebra K R] where
  f : R → R → R → K
  left : ∀ a b c, f a b c = f b a c
  right : ∀ a b c, f a b c = f a c b
  add : ∀ a b c d, f (a+b) c d = f a c d + f b c d
  smul : ∀ (t : K) a b c, f (t • a) b c = t * f a b c

variable (T : Tri K R) (V : Submodule K R)
theorem Tri.add₂ (a b c d : R) : T.f a (b+c) d = T.f a b d + T.f a c d := by
  rw [T.left, T.add, T.left b, T.left c]

theorem Tri.add₃ (a b c d : R) : T.f a b (c+d) = T.f a b c + T.f a b d := by
  rw [T.right, T.add₂, T.right a c, T.right a d]

def sym (F : R → R → R → K) (x y z : R) :=
  F x y z + F x z y + F y x z + F y z x + F z x y + F z y x

/-- Mixed coefficient obtained by three finite differences. -/
theorem polar (F : R → R → R → K)
    (h₁ : ∀ a b c d, F (a+b) c d = F a c d + F b c d)
    (h₂ : ∀ a b c d, F a (b+c) d = F a b d + F a c d)
    (h₃ : ∀ a b c d, F a b (c+d) = F a b c + F a b d)
    (h : ∀ a ∈ V, F a a a = 0) (x y z : R) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    sym F x y z = 0 := by
  have hxyz := h _ (V.add_mem (V.add_mem hx hy) hz)
  have hxy := h _ (V.add_mem hx hy)
  have hxz := h _ (V.add_mem hx hz)
  have hyz := h _ (V.add_mem hy hz)
  simp only [h₁,h₂,h₃] at hxyz hxy hxz hyz
  unfold sym
  linear_combination hxyz - hxy - hxz - hyz + h x hx + h y hy + h z hz

def six (a b c x y z : R) :=
  sym (fun i j k => T.f (i*a) (j*b) (k*c)) x y z

theorem shared (a b c : R) (h : ∀ u ∈ V, T.f (u*a) (u*b) (u*c) = 0)
    (x y z : R) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    six T a b c x y z = 0 :=
  polar V (fun i j k => T.f (i*a) (j*b) (k*c))
    (by intros; simp only [add_mul,T.add]) (by intros; simp only [add_mul,T.add₂])
    (by intros; simp only [add_mul,T.add₃]) h x y z hx hy hz

variable [CharZero K]

theorem first_slot (a : R) (h : ∀ u ∈ V, T.f (u*a) (u*a) (u*a) = 0)
    (x y z : R) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    T.f (x*a) (y*a) (z*a) = 0 := by
  have e := shared T V a a a h x y z hx hy hz
  suffices he : (6:K) * T.f (x*a) (y*a) (z*a) = 0 from
    (mul_eq_zero.mp he).resolve_left (by norm_num)
  simp only [six,sym,T.left,T.right] at e ⊢
  linear_combination e

def full (a b c d e f x y z : R) :=
  sym (fun i j k => six T (i*a) (j*b) (k*c) d e f) x y z

theorem base_relation
    (h : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, T.f (u*v*w) (u*v*w) (u*v*w) = 0)
    (a b c d e f x y z : R) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hd : d ∈ V) (he : e ∈ V) (hf : f ∈ V) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    full T a b c d e f x y z = 0 := by
  refine polar V (fun i j k => six T (i*a) (j*b) (k*c) d e f) ?_ ?_ ?_ ?_ x y z hx hy hz
  · intros; simp only [six,sym,add_mul,mul_add,T.add]; ring
  · intros; simp only [six,sym,add_mul,mul_add,T.add₂]; ring
  · intros; simp only [six,sym,add_mul,mul_add,T.add₃]; ring
  intro u hu
  refine shared T V _ _ _ ?_ d e f hd he hf
  intro v hv
  simp only [← mul_assoc]
  rw [mul_comm (v*u) a, mul_comm (v*u) b, mul_comm (v*u) c]
  apply first_slot T V _ _ a b c ha hb hc
  intro w hw
  simpa only [mul_assoc] using h w hw v hv u hu

/- Only the balanced multidegree is needed for three arbitrary pure powers. -/
set_option maxHeartbeats 3000000 in
theorem base
    (h : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, T.f (u*v*w) (u*v*w) (u*v*w) = 0)
    (x y z : R) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    T.f (x^3) (y^3) (z^3) = 0 := by
  suffices he : (72:K) * T.f (x^3) (y^3) (z^3) = 0 from
    (mul_eq_zero.mp he).resolve_left (by norm_num)
  have h0 := base_relation T V h x y z x y z x y z hx hy hz hx hy hz hx hy hz
  have h1 := base_relation T V h x y y x y z x z z hx hy hy hx hy hz hx hz hz
  have h2 := base_relation T V h x x z x y z y y z hx hx hz hx hy hz hy hy hz
  have h3 := base_relation T V h x x y x z z y y z hx hx hy hx hz hz hy hy hz
  have h4 := base_relation T V h x x z x y y y z z hx hx hz hx hy hy hy hz hz
  have h5 := base_relation T V h x x y x y y z z z hx hx hy hx hy hy hz hz hz
  have h6 := base_relation T V h x x y x y z y z z hx hx hy hx hy hz hy hz hz
  have h7 := base_relation T V h x x z x z z y y y hx hx hz hx hz hz hy hy hy
  have h8 := base_relation T V h x x x y y z y z z hx hx hx hy hy hz hy hz hz
  have h9 := base_relation T V h x x x y y y z z z hx hx hx hy hy hy hz hz hz
  rw [show x^3 = x*(x*x) by ring, show y^3 = y*(y*y) by ring, show z^3 = z*(z*z) by ring]
  simp only [full,T.left,T.right,six,sym,mul_comm,mul_left_comm] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  linear_combination 72 * h0 - 54 * h1 - 54 * h2 + 54 * h3 + 54 * h4 - 9 * h5 - 54 * h6 - 9 * h7 - 9 * h8 + 11 * h9

set_option maxHeartbeats 1500000 in
theorem raise_degree {m : ℕ}
    (h : ∀ a b c : R, a ∈ V^(m+2) → b ∈ V^(m+2) → c ∈ V^(m+2) →
      ∀ u ∈ V, T.f (u*a) (u*b) (u*c) = 0)
    (x y z A B C : R) (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V)
    (hA : A ∈ V^m) (hB : B ∈ V^m) (hC : C ∈ V^m) :
    T.f (x^3*A) (y^3*B) (z^3*C) = 0 := by
  have mem (u v : R) {w : R} (hu : u ∈ V) (hv : v ∈ V) (hw : w ∈ V^m) :
      u*v*w ∈ V^(m+2) := by
    rw [add_comm m, pow_add, pow_two]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul hu hv) hw

  suffices he : (6:K) * T.f (x^3*A) (y^3*B) (z^3*C) = 0 from
    (mul_eq_zero.mp he).resolve_left (by norm_num)
  have h0 := shared T V (x*x*A) (y*y*B) (z*z*C) (h (x*x*A) (y*y*B) (z*z*C) (mem x x hx hx hA) (mem y y hy hy hB) (mem z z hz hz hC)) x y z hx hy hz
  have h1 := shared T V (x*x*A) (y*z*B) (z*z*C) (h (x*x*A) (y*z*B) (z*z*C) (mem x x hx hx hA) (mem y z hy hz hB) (mem z z hz hz hC)) x y y hx hy hy
  have h2 := shared T V (x*y*A) (y*y*B) (z*z*C) (h (x*y*A) (y*y*B) (z*z*C) (mem x y hx hy hA) (mem y y hy hy hB) (mem z z hz hz hC)) x x z hx hx hz
  have h3 := shared T V (x*y*A) (y*z*B) (z*z*C) (h (x*y*A) (y*z*B) (z*z*C) (mem x y hx hy hA) (mem y z hy hz hB) (mem z z hz hz hC)) x x y hx hx hy
  have h4 := shared T V (x*z*A) (y*y*B) (z*z*C) (h (x*z*A) (y*y*B) (z*z*C) (mem x z hx hz hA) (mem y y hy hy hB) (mem z z hz hz hC)) x x y hx hx hy
  have h5 := shared T V (y*y*A) (y*z*B) (z*z*C) (h (y*y*A) (y*z*B) (z*z*C) (mem y y hy hy hA) (mem y z hy hz hB) (mem z z hz hz hC)) x x x hx hx hx
  have h6 := shared T V (y*z*A) (y*y*B) (z*z*C) (h (y*z*A) (y*y*B) (z*z*C) (mem y z hy hz hA) (mem y y hy hy hB) (mem z z hz hz hC)) x x x hx hx hx
  rw [show x^3 = x*(x*x) by ring, show y^3 = y*(y*y) by ring, show z^3 = z*(z*z) by ring]
  simp only [six,sym,mul_comm,mul_left_comm] at h0 h1 h2 h3 h4 h5 h6 ⊢
  linear_combination 6 * h0 - 3 * h1 - 3 * h2 + 3 * h3 - 3 * h4 - 1 * h5 + 2 * h6

end
end PermPaper4Barriers.Cubic
