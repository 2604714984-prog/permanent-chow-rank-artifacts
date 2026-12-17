module
public import PermExit4.Open
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {K X Y I : Type*} [Field K]
open Polynomial

def axisRing (u : X → K) (D : Polynomial K) : Subalgebra K (X → K) where
  carrier := {f | ∃ (p : Polynomial K) (n : ℕ), ∀ x, f x * D.eval (u x) ^ n = p.eval (u x)}
  add_mem' := by
    intro f g
    rintro ⟨p,n,h⟩ ⟨q,m,h'⟩
    refine ⟨p*D^m+q*D^n,n+m,fun x => ?_⟩
    rw [Pi.add_apply,eval_add,eval_mul,eval_mul,eval_pow,eval_pow,← h,← h',pow_add]; ring
  mul_mem' := by
    intro f g
    rintro ⟨p,n,h⟩ ⟨q,m,h'⟩
    refine ⟨p*q,n+m,fun x => ?_⟩
    rw [Pi.mul_apply,eval_mul,← h,← h',pow_add]; ring
  algebraMap_mem' r := ⟨C r,0,fun x => by simp⟩

theorem axis_domain {u : X → K} {D : Polynomial K} (hu : Set.Infinite (Set.range u)) (hd : ∀ x, D.eval (u x) ≠ 0) :
    NoZeroDivisors (axisRing u D) := by
  constructor
  rintro ⟨f,p,n,h⟩ ⟨g,q,m,h'⟩ he
  have e : p*q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hu.mono
    rintro _ ⟨x,rfl⟩
    change (p*q).eval _ = eval _ 0
    have hz : f x * g x = 0 := congrFun (congrArg Subtype.val he) x
    simp only [eval_mul,← h,← h',eval_zero]
    rw [show f x * D.eval (u x) ^ n * (g x * D.eval (u x) ^ m) = f x * g x * (D.eval (u x) ^ n * D.eval (u x) ^ m) by ring,
      hz,zero_mul]
  rcases mul_eq_zero.mp e with rfl|rfl
  · left; exact Subtype.ext (funext fun x =>
      (mul_eq_zero.mp ((h x).trans eval_zero)).resolve_right (pow_ne_zero _ (hd x)))
  · right; exact Subtype.ext (funext fun x =>
      (mul_eq_zero.mp ((h' x).trans eval_zero)).resolve_right (pow_ne_zero _ (hd x)))

def line (K : Type*) [Field K] := axisRing (id : K → K) 1
def laurent (K : Type*) [Field K] := axisRing (Units.val : Kˣ → K) Polynomial.X

theorem line_coord : (fun x : K => x) ∈ line K := ⟨Polynomial.X,0,by simp⟩
theorem unit_coord : (fun x : Kˣ => (x : K)) ∈ laurent K := ⟨Polynomial.X,0,by simp⟩
theorem inv_coord : (fun x : Kˣ => (↑x⁻¹ : K)) ∈ laurent K := ⟨1,1,by simp⟩

theorem line_domain [CharZero K] : NoZeroDivisors (line K) :=
  by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact axis_domain (by simpa using (Set.infinite_univ (α := K))) (by simp)

theorem laurent_domain [CharZero K] : NoZeroDivisors (laurent K) :=
  by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact axis_domain (by
    apply ((Set.infinite_univ (α := K)).sdiff (Set.finite_singleton (0 : K))).mono
    exact fun x hx => ⟨Units.mk0 x hx.2,rfl⟩) (by simp)

theorem point_nonzero {R : Subalgebra K (X → K)} {f : R} (h : f ≠ 0) :
    ∃ x, f.val x ≠ 0 := by
  by_contra! he
  exact h (Subtype.ext (funext he))

theorem meet_one {R : Subalgebra K (X → K)} [NoZeroDivisors R] {f g : X → K}
    (hf : f ∈ R) (hg : g ∈ R) {x y : X} (hx : f x ≠ 0) (hy : g y ≠ 0) :
    ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  have h1 : (⟨f,hf⟩ : R) ≠ 0 := fun h => hx (congrFun (congrArg Subtype.val h) x)
  have h2 : (⟨g,hg⟩ : R) ≠ 0 := fun h => hy (congrFun (congrArg Subtype.val h) y)
  obtain ⟨z,hz⟩ := point_nonzero (mul_ne_zero h1 h2)
  exact ⟨z,left_ne_zero_of_mul hz,right_ne_zero_of_mul hz⟩

theorem domain_of_meet {R : Subalgebra K (X → K)}
    (h : ∀ f ∈ R, ∀ g ∈ R, ∀ x y, f x ≠ 0 → g y ≠ 0 → ∃ z, f z ≠ 0 ∧ g z ≠ 0) :
    NoZeroDivisors R := by
  constructor
  intro f g he
  by_contra! hn
  obtain ⟨x,hx⟩ := point_nonzero hn.1
  obtain ⟨y,hy⟩ := point_nonzero hn.2
  obtain ⟨z,hz,hz'⟩ := h _ f.property _ g.property x y hx hy
  exact mul_ne_zero hz hz' (congrFun (congrArg Subtype.val he) z)

theorem power_domain (R : Subalgebra K (X → K)) [NoZeroDivisors R] (I : Type*) [Fintype I] :
    NoZeroDivisors (powerRing R I) :=
  domain_of_meet fun _ h _ h' => powers_meet h h'

def productRing (R : Subalgebra K (X → K)) (S : Subalgebra K (Y → K)) :
    Subalgebra K (X × Y → K) where
  carrier := {f | (∀ y, (fun x => f (x,y)) ∈ R) ∧ ∀ x, (fun y => f (x,y)) ∈ S}
  add_mem' := fun hf hg => ⟨fun y => R.add_mem (hf.1 y) (hg.1 y),
    fun x => S.add_mem (hf.2 x) (hg.2 x)⟩
  mul_mem' := fun hf hg => ⟨fun y => R.mul_mem (hf.1 y) (hg.1 y),
    fun x => S.mul_mem (hf.2 x) (hg.2 x)⟩
  algebraMap_mem' r := ⟨fun _ => R.algebraMap_mem r,fun _ => S.algebraMap_mem r⟩

theorem product_domain (R : Subalgebra K (X → K)) (S : Subalgebra K (Y → K))
    [NoZeroDivisors R] [NoZeroDivisors S] : NoZeroDivisors (productRing R S) := by
  apply domain_of_meet
  rintro f ⟨hf,hf'⟩ g ⟨hg,hg'⟩ ⟨a,b⟩ ⟨c,d⟩ h1 h2
  obtain ⟨x,hx,hx'⟩ := meet_one (hf b) (hg d) h1 h2
  obtain ⟨y,hy,hy'⟩ := meet_one (hf' x) (hg' x) hx hx'
  exact ⟨(x,y),hy,hy'⟩

theorem extend_identity {R : Subalgebra K (X → K)} [NoZeroDivisors R] [Fintype I]
    {U : Set (I → X)} (hu : Patch R U) {f : (I → X) → K} (hr : f ∈ powerRing R I)
    (h : ∀ x ∈ U, f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨p,hp,⟨y,hy⟩,hh⟩ := hu
  intro x
  by_contra hn
  obtain ⟨z,hz,hz'⟩ := powers_meet hp hr y x hy hn
  exact hz' (h z (hh z hz))

end PermExit4

