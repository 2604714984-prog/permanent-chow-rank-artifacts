module

public import PermR90P5Border.QuadraticPull
public import PermR90P5Border.MixedUniform

/-! Constant terms of the actual saturated pullback and mixed leakage.
A functional annihilating the square of the maximal ideal sees only
the constant term of the quadratic and the linear graph coordinate. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module LinearMap IsLocalRing Cubic Mixed

section Scalars
variable {k B : Type*} [Field k] [CommRing B] [Algebra k B]

theorem linear_product (m : Ideal B) (ε : Dual k B)
    (hε : ∀ x : B, x - ε x • (1 : B) ∈ m) (f : Dual k B)
    (hf : ∀ u ∈ m^2, f u = 0) {x : B} (hx : x ∈ m) (v : B) :
    f (x * v) = f x * ε v := by
  have hz := hf (x * (v - ε v • (1 : B))) (by
    rw [sq]
    exact Ideal.mul_mem_mul hx (hε v))
  rw [mul_sub, mul_smul_comm, mul_one, map_sub, map_smul, smul_eq_mul,
    sub_eq_zero, mul_comm (ε v)] at hz
  exact hz

end Scalars

variable {F K : Type*} [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))
    (s : Order.Separated (X G I)) [CharZero F] [CharZero (ResidueField O)]
local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)
local notation "𝔪" => Order.rad (X G I)
local notation "S₀" => S T O I swap a


theorem mixed_rank (ε : Dual κ A) (ps : PureSplit T O I swap a)
    (hε : ∀ x, x - ε x • (1 : A) ∈ 𝔪) (r : Fin 5) (hr : r ≠ a)
    (f : Dual κ A) (hf : ∀ u ∈ 𝔪^2, f u = 0) :
    leak ((Band.constants (C G I s) ε).map
      (delta (fun b j => f (bar G I j (cell swap r b))))) (edges κ) ≤
        loss T O 2 I - finrank κ S₀ := by
  refine le_trans (leak_mono _ ?_) (mixed_bound ps hr)
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  convert mixed_image G I s hv r f using 1
  funext b j
  rw [delta_apply,map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hx : bar G I i (cell swap r b) ∈ 𝔪 := by
    rw [bar_other G I _ _ _ hr]
    exact Ideal.subset_span ⟨_,rfl⟩
  exact (linear_product 𝔪 ε hε f hf hx (v i j)).symm

theorem count_constants (ε : Dual κ A) (h : FreeFactors K T) (h1 : ε 1 = 1) :
    10 * I.card + finrank κ S₀ ≤ finrank κ (Band.constants (C G I s) ε) +
      I.card * finrank κ S₀ := by
  have hh := Band.count (C_over G I s) h1
  rw [C_rank G I s h, fiber_dim G I h] at hh
  exact hh

theorem equality_constants (ε : Dual κ A) (h : FreeFactors K T) (h1 : ε 1 = 1)
    (he : ∀ x, x ∈ 𝔪 ↔ ε x = 0) (hi : I.card = 5) (hs : finrank κ S₀ = 11)
    (hc : finrank κ (Band.constants (C G I s) ε) ≤ 6) :
    ∀ u ∈ 𝔪, ∀ v ∈ S₀, Band.tensor v u ∈ C G I s := by
  intro u hu v hv
  apply Band.full_kernel (C_over G I s) h1 _ ((he u).mp hu) hv
  rw [C_rank G I s h, fiber_dim G I h, hs, hi]
  omega

end PermR90P5Border.Bridge.Axis

