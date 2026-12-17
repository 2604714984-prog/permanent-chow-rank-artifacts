module
public import PermPaper4Barriers.CubicPolar
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation

noncomputable section
namespace PermPaper4Barriers.Cubic
@[expose] public section
variable {R K : Type} [Field K] [CommRing R] [Algebra K R]
variable (T : Tri K R) (V : Submodule K R) [CharZero K]

/-- Polarize only three factors, keeping an arbitrary remaining product. -/
theorem cubes {m : ℕ} (F : R → K) (ha : ∀ u v, F (u+v) = F u + F v)
    (h : ∀ x ∈ V, ∀ a ∈ V^m, F (x^3*a) = 0) (p : R) (hp : p ∈ V^(m+3)) : F p = 0 := by
  rw [pow_succ', pow_succ', pow_succ'] at hp
  refine Submodule.mul_induction_on (C := fun t => F t = 0) hp ?_ ?_
  case refine_2 => intro u v hu hv; rw [ha,hu,hv,add_zero]
  case refine_1 =>
    intro x hx q hq
    refine Submodule.mul_induction_on (C := fun t => F (x*t) = 0) hq ?_ ?_
    case refine_2 => intro u v hu hv; rw [mul_add,ha,hu,hv,add_zero]
    case refine_1 =>
      intro y hy r hr
      refine Submodule.mul_induction_on (C := fun t => F (x*(y*t)) = 0) hr ?_ ?_
      case refine_2 => intro u v hu hv; rw [mul_add,mul_add,ha,hu,hv,add_zero]
      case refine_1 =>
        intro z hz a hA
        have e := polar V (fun i j k => F (i*(j*(k*a))))
          (by intros; simp only [add_mul,ha]) (by intros; simp only [add_mul,mul_add,ha])
          (by intros; simp only [add_mul,mul_add,ha])
          (fun u hu => by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h u hu a hA)
          x y z hx hy hz
        suffices he : (6:K) * F (x*(y*(z*a))) = 0 from
          (mul_eq_zero.mp he).resolve_left (by norm_num)
        simp only [sym,mul_left_comm] at e ⊢
        linear_combination e

theorem extend_cubes {m : ℕ}
    (h : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, ∀ a ∈ V^m, ∀ b ∈ V^m, ∀ c ∈ V^m,
      T.f (x^3*a) (y^3*b) (z^3*c) = 0) :
    ∀ p ∈ V^(m+3), ∀ q ∈ V^(m+3), ∀ r ∈ V^(m+3), T.f p q r = 0 := by
  intro p hp q hq r hr
  refine cubes V (fun u => T.f u q r) (fun _ _ => T.add ..) ?_ p hp
  intro x hx a ha
  refine cubes V (fun u => T.f (x^3*a) u r) (fun _ _ => T.add₂ ..) ?_ q hq
  intro y hy b hb
  refine cubes V (fun u => T.f (x^3*a) (y^3*b) u) (fun _ _ => T.add₃ ..) ?_ r hr
  intro z hz c hc
  exact h x hx y hy z hz a ha b hb c hc

def Tri.scale (u : R) : Tri K R where
  f a b c := T.f (u*a) (u*b) (u*c)
  left _ _ _ := T.left ..
  right _ _ _ := T.right ..
  add _ _ _ _ := by rw [mul_add,T.add]
  smul _ _ _ _ := by rw [mul_smul_comm,T.smul]

theorem all_products {n : ℕ} (hn : 3 ≤ n)
    (h : ∀ w : Fin n → R, (∀ i, w i ∈ V) →
      T.f (∏ i, w i) (∏ i, w i) (∏ i, w i) = 0) :
    ∀ p ∈ V^n, ∀ q ∈ V^n, ∀ r ∈ V^n, T.f p q r = 0 := by
  induction n, hn using Nat.le_induction generalizing T with
  | base =>
    refine extend_cubes T V (m := 0) ?_
    intro x hx y hy z hz a ha b hb c hc
    rw [pow_zero,Submodule.mem_one] at ha hb hc
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    obtain ⟨k,rfl⟩ := hc
    have e : T.f (x^3) (y^3) (z^3) = 0 := by
      refine base T V ?_ x y z hx hy hz
      intro u hu v hv w hw
      have hw' : ∀ i : Fin 3, ![u,v,w] i ∈ V := by
        intro i
        fin_cases i <;> simp [hu,hv,hw]
      simpa [Fin.prod_univ_succ,mul_assoc] using h _ hw'
    rw [mul_comm _ (algebraMap K R i),mul_comm _ (algebraMap K R j),
      mul_comm _ (algebraMap K R k),← Algebra.smul_def,← Algebra.smul_def,← Algebra.smul_def,
      T.smul,T.left,T.smul,T.right,T.left,T.smul,T.left,T.right,T.left,e]
    simp
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 3 m] at h ih ⊢
    refine extend_cubes T V (m := m+1) ?_
    intro x hx y hy z hz a ha b hb c hc
    refine raise_degree T V ?_ x y z a b c hx hy hz ha hb hc
    intro a b c ha hb hc u hu
    refine ih (T.scale u) ?_ a ha b hb c hc
    intro w hw
    have hw' : ∀ i, (Fin.cons u w : Fin (m+3+1) → R) i ∈ V := by
      intro i
      cases i using Fin.cases with
      | zero => simpa using hu
      | succ i => simpa using hw i
    simpa only [Tri.scale,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ] using h _ hw'

end
end PermPaper4Barriers.Cubic
