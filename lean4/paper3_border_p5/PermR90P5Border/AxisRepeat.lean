module

public import PermR90P5Border.QuadraticPull
public import PermR90P5Border.MixedUniform

/-! A nonzero square in the column-uniform fiber forces a copy of every
constant matrix in the corresponding repeated-row image. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module Finset IsLocalRing Cubic Mixed

variable {F : Type*} [Field F] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)
local notation "𝔪" => Order.rad (X G I)

theorem square_read (ε : Dual κ A) (hε : ∀ x, x - ε x • (1 : A) ∈ 𝔪)
    (f : Dual κ A) (hf : ∀ u ∈ 𝔪^3, f u = 0) (z : A) (hz : z ∈ 𝔪) (x : A) :
    f (z * (z * x)) = f (z ^ 2) * ε x := by
  have h : z^2 * (x - ε x • (1 : A)) ∈ 𝔪^3 := by
    rw [show 3 = 2 + 1 by rfl,pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hz _) (hε x)
  have he := hf _ h
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [← mul_assoc, ← sq, he, mul_comm]

theorem square_rank (s : Order.Separated (X G I)) [CharZero F] [CharZero κ]
    (ps : PureSplit T O I swap a) (ε : Dual κ A) (hε : ∀ x, x - ε x • (1 : A) ∈ 𝔪) :
    (∀ r, r ≠ a → ∀ j b, bar G I j (cell swap r b) =
      if b = j then bar G I 0 (cell swap r 0) else 0) →
      ∀ r, r ≠ a → ∀ f : Dual κ A, (∀ u ∈ 𝔪^3, f u = 0) →
        f (bar G I 0 (cell swap r 0) ^ 2) ≠ 0 →
        finrank κ (Band.constants (C G I s) ε) ≤ loss T O 2 I - finrank κ (S T O I swap a) := by
  intro form r hr f hf hne
  let z := bar G I 0 (cell swap r 0)
  have hz : z ∈ 𝔪 := by
    rw [show z = _ from bar_other G I 0 r 0 hr]
    exact Ideal.subset_span (Set.mem_range_self _)
  have hle : Band.constants (C G I s) ε ≤ (batch T O 2 I).map (block κ swap r r) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [← Submodule.smul_mem_iff _ hne]
    have he : f (z^2) • Band.read ε v =
        (fun b c => f (∑ i, bar G I i (cell swap r b) *
          ∑ j, bar G I j (cell swap r c) * v i j)) := by
      funext b c
      change f (z^2) * ε (v b c) = _
      rw [sum_eq_single_of_mem b (mem_univ _)]
      · rw [sum_eq_single_of_mem c (mem_univ _)]
        · rw [form r hr b b,ite_eq_left rfl,form r hr c c,ite_eq_left rfl]
          exact (square_read G I ε hε f hf z hz (v b c)).symm
        intro j _ hj
        rw [form r hr j c,ite_eq_right hj.symm,zero_mul]
      intro i _ hi
      rw [form r hr i b,ite_eq_right hi.symm,zero_mul]
    exact he.symm ▸ repeated_image G I s hv r f
  exact (Submodule.finrank_mono hle).trans (repeat_bound ps hr)

end PermR90P5Border.Bridge.Axis

