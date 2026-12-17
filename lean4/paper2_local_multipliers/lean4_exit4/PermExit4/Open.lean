module
public import PermExit4.AffineHull
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {K Y I J : Type*} [Field K]
open Function

/-- Coordinate rings are represented faithfully on rational points. -/
def powerRing (A : Subalgebra K (Y → K)) (I : Type*) : Subalgebra K ((I → Y) → K) where
  carrier := {f | ∀ p : Y → I → Y, (∀ i, (∀ y, p y i = y) ∨ ∃ a, ∀ y, p y i = a) →
    (fun y => f (p y)) ∈ A}
  add_mem' := fun hf hg p hp => A.add_mem (hf p hp) (hg p hp)
  mul_mem' := fun hf hg p hp => A.mul_mem (hf p hp) (hg p hp)
  algebraMap_mem' := fun r _ _ => A.algebraMap_mem r

variable {A : Subalgebra K (Y → K)}

theorem power_coord {f : Y → K} (hf : f ∈ A) (i : I) :
    (fun x : I → Y => f (x i)) ∈ powerRing A I := by
  intro p hp
  rcases hp i with h|⟨a,h⟩
  · simpa only [h] using hf
  · simp only [h]
    exact A.algebraMap_mem (f a)

theorem power_pull {f : (I → Y) → K} (hf : f ∈ powerRing A I) (e : I → J) :
    (fun x : J → Y => f (x ∘ e)) ∈ powerRing A J :=
  fun p hp => hf (fun y => p y ∘ e) (fun i => hp (e i))

theorem powers_meet [NoZeroDivisors A] [Fintype I] {f g : (I → Y) → K}
    (hf : f ∈ powerRing A I) (hg : g ∈ powerRing A I)
    (x y : I → Y) (hx : f x ≠ 0) (hy : g y ≠ 0) :
    ∃ z, f z ≠ 0 ∧ g z ≠ 0 := by
  classical
  suffices ∀ s : Finset I, ∀ u v, f u ≠ 0 → g v ≠ 0 →
      (∀ j ∉ s, u j = v j) → ∃ z, f z ≠ 0 ∧ g z ≠ 0 from
    this univ x y hx hy (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro u v hu hv h
    have e : u = v := funext fun j => h j (by simp)
    exact ⟨v, e ▸ hu, hv⟩
  | insert i s _ ih =>
    intro u v hu hv h
    have hp (a : I → Y) (j : I) : (∀ t, update a i t j = t) ∨
        ∃ b, ∀ t, update a i t j = b := by
      by_cases e : j = i
      · exact Or.inl (by simp [e])
      · exact Or.inr ⟨a j, fun _ => update_of_ne e _ _⟩
    let l : A := ⟨_,hf (update u i) (hp u)⟩
    let r : A := ⟨_,hg (update v i) (hp v)⟩
    have hl : l ≠ 0 := fun e => hu (by simpa [l] using congrFun (congrArg Subtype.val e) (u i))
    have hr : r ≠ 0 := fun e => hv (by simpa [r] using congrFun (congrArg Subtype.val e) (v i))
    have nz : ∃ t, f (update u i t) * g (update v i t) ≠ 0 := by
      by_contra! h0
      exact mul_ne_zero hl hr (Subtype.ext (funext h0))
    obtain ⟨t,ht⟩ := nz
    apply ih _ _ (left_ne_zero_of_mul ht) (right_ne_zero_of_mul ht)
    intro j hj
    by_cases e : j = i
    · simp [e]
    · simp [e,h j (by simp [e,hj])]

/-- Containing a nonempty principal open suffices. -/
def Patch (A : Subalgebra K (Y → K)) (U : Set (I → Y)) :=
  ∃ f ∈ powerRing A I, (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → x ∈ U

variable [Nonempty Y]
theorem patch_all : Patch A (Set.univ : Set (I → Y)) :=
  ⟨1,one_mem _,⟨fun _ => Classical.arbitrary Y,one_ne_zero⟩,fun _ _ => Set.mem_univ _⟩

theorem patch_pull {U : Set (I → Y)} (h : Patch A U) (e : I ↪ J) :
    Patch A {x : J → Y | x ∘ e ∈ U} := by
  obtain ⟨f,hf,⟨x,hx⟩,hu⟩ := h
  obtain ⟨y,hy⟩ := e.injective.surjective_comp_right x
  change y ∘ e = x at hy
  exact ⟨_,power_pull hf e,⟨y,by rwa [hy]⟩,fun z => hu _⟩

omit [Nonempty Y] in
theorem patch_inter [NoZeroDivisors A] [Fintype I] {U V : Set (I → Y)}
    (h : Patch A U) (g : Patch A V) : Patch A (U ∩ V) := by
  obtain ⟨f,hf,⟨x,hx⟩,hu⟩ := h
  obtain ⟨q,hq,⟨y,hy⟩,hv⟩ := g
  obtain ⟨z,h1,h2⟩ := powers_meet hf hq x y hx hy
  exact ⟨f*q,mul_mem hf hq,⟨z,mul_ne_zero h1 h2⟩,fun w hw =>
    ⟨hu w (left_ne_zero_of_mul hw),hv w (right_ne_zero_of_mul hw)⟩⟩

theorem patch_family [NoZeroDivisors A] [Fintype I] {U : J → Set (I → Y)}
    (h : ∀ j, Patch A (U j)) (t : Finset J) :
    Patch A {x | ∀ j ∈ t, x ∈ U j} := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (patch_all (I := I) (A := A))
  | insert a t _ ih =>
    convert patch_inter (h a) ih using 1
    ext; simp

variable {X V : Type*} [AddCommGroup V] [Module K V] {R : Subalgebra K (X → K)}

def Regular (R : Subalgebra K (X → K)) (f : X → V) :=
  ∀ l : V →ₗ[K] K, (fun x => l (f x)) ∈ R

theorem regular_const (v : V) : Regular R (fun _ => v) := fun l => R.algebraMap_mem (l v)

theorem Regular.add {f g : X → V} (hf : Regular R f) (hg : Regular R g) :
    Regular R (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact R.add_mem (hf l) (hg l)

theorem Regular.sub {f g : X → V} (hf : Regular R f) (hg : Regular R g) :
    Regular R (fun x => f x - g x) := by
  intro l
  simp only [map_sub]
  exact R.sub_mem (hf l) (hg l)

theorem Regular.smul {f : X → V} {g : X → K} (hg : g ∈ R) (hf : Regular R f) :
    Regular R (fun x => g x • f x) := by
  intro l
  simp only [map_smul, smul_eq_mul]
  exact R.mul_mem hg (hf l)

theorem Regular.map {W : Type*} [AddCommGroup W] [Module K W] {f : X → V}
    (hf : Regular R f) (L : V →ₗ[K] W) : Regular R (fun x => L (f x)) :=
  fun l => hf (l.comp L)

theorem regular_sum (s : Finset I) {f : I → X → V} (h : ∀ i ∈ s, Regular R (f i)) :
    Regular R (fun x => ∑ i ∈ s, f i x) := by
  intro l
  simp only [map_sum]
  convert R.sum_mem (t := s) (f := fun i x => l (f i x)) (fun i hi => h i hi l) using 1
  funext x; simp

end PermExit4

