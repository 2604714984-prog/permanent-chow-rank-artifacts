module
public import PermExit4.Chow

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K σ : Type*} [Field K] [Fintype σ] {n m : ℕ}
open MvPolynomial

variable {Y : Type*} {φ : Y → MvPolynomial σ K} {R : Subalgebra K (Y → K)}
  {U : Set (Fin m → Y)} {P : MvPolynomial σ K}

theorem lifted_generated (hn : 0 < n)
    (hi : products (linearForms K σ) n ⊆ Set.range φ)
    (hP : P ∈ AddSubmonoid.closure (products (linearForms K σ) n)) (a : K) :
    (a,P) ∈ hull K φ := by
  have mem (p) (hp : p ∈ products (linearForms K σ) n) : ((1 : K),p) ∈ hull K φ := by
    obtain ⟨x,rfl⟩ := hi hp
    exact Submodule.subset_span ⟨x,rfl⟩
  have z := mem _ (split_zero hn)
  have hp : ((0 : K),P) ∈ hull K φ := by
    induction hP using AddSubmonoid.closure_induction with
    | mem x hx => simpa using (hull K φ).sub_mem (mem x hx) z
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => simpa using (hull K φ).add_mem hx hy
  simpa using (hull K φ).add_mem ((hull K φ).smul_mem a z) hp

variable [CharZero K]

/-- Extend in the full parameter ring before choosing any special preimages. -/
theorem pure_chow [NoZeroDivisors R] (hn : 0 < n) (hφ : Regular R φ)
    (hi : products (linearForms K σ) n ⊆ Set.range φ) (hu : Patch R U)
    {f : MvPolynomial σ K → K} (hf : f ∈ polynomials K _ (2*m))
    (he : ∀ y ∈ U, f (∑ i, φ (y i)) = 0)
    (hP : P ∈ AddSubmonoid.closure (products (linearForms K σ) n)) : f P = 0 := by
  have reg : Regular (powerRing R (Fin m)) (fun y => ∑ i, φ (y i)) :=
    regular_sum _ (f := fun (i : Fin m) (y : Fin m → Y) => φ (y i))
      (fun i _ l => power_coord (hφ l) i)
  have extn := extend_identity hu (poly_pull reg hf) he
  refine pure_twice hn hf ?_ P hP
  intro y hy
  choose x hx using fun i => hi (hy i)
  simpa only [hx] using extn x

def StrongBarrier (K : Type*) [Field K] (φ : Y → MvPolynomial σ K)
    (P : MvPolynomial σ K) (U : Set (Fin m → Y)) :=
  Witness K φ P U ∧ NoIdentity K φ P U true ∧
    ¬ ∃ Q ∈ polynomials K (MvPolynomial σ K) (2*m), Q 0 = 0 ∧
      ∀ y ∈ U, Q (residual φ P y) = 1

theorem strong_chow [Nonempty Y] [NoZeroDivisors R] [Module.Finite K (hull K φ)]
    (hn : 0 < n) (hm : 0 < m) (hφ : Regular R φ)
    (hi : products (linearForms K σ) n ⊆ Set.range φ) (hu : Patch R U)
    (hP : P ∈ AddSubmonoid.closure (products (linearForms K σ) n)) :
    StrongBarrier K φ P U := by
  have hw := open_witness hφ hm (lifted_generated hn hi hP _) hu
  refine ⟨hw,no_identity hw true,?_⟩
  rintro ⟨Q,hQ,h0,h⟩
  have h1 := (polynomials K _ (2*m)).sub_mem (poly_const _ 1) (poly_translate hQ (-P))
  have h2 := pure_chow hn hφ hi hu h1 (fun y hy => by
    simp only [Pi.sub_apply,← sub_eq_add_neg]
    exact sub_eq_zero.mpr (h y hy).symm) hP
  simp [h0] at h2

theorem ordinary_permanent (hn : 2 ≤ n) (hm : 0 < m)
    {U : Set (Fin m → Slots K (Fin n × Fin n) n)} (hu : Patch (slotRing K _ _) U) :
    StrongBarrier K ordinary (permanent K n) U := by
  have := ordinary_finite (K := K) (σ := Fin n × Fin n) (n := n)
  have := slot_domain (K := K) (σ := Fin n × Fin n) (n := n)
  exact strong_chow (by omega : 0 < n) hm ordinary_regular image_products.ge hu
    (permanent_generated K n)

theorem weighted_permanent (hn : 2 ≤ n) (hm : 0 < m)
    {U : Set (Fin m → Kˣ × Slots K (Fin n × Fin n) n)} (hu : Patch (weightRing K _ _) U) :
    StrongBarrier K weighted (permanent K n) U := by
  have := weighted_finite (K := K) (σ := Fin n × Fin n) (n := n)
  have := weight_domain (K := K) (σ := Fin n × Fin n) (n := n)
  refine strong_chow (by omega : 0 < n) hm weighted_regular ?_ hu (permanent_generated K n)
  rw [← image_products]
  rintro _ ⟨x,rfl⟩
  exact ⟨(1,x),by simp [weighted]⟩

end PermExit4

