module

public import PermR90P5Border.QuadraticPull

/-! The equality case uses a diagonal linear combination in the actual pure
block. One nonzero diagonal coefficient suffices for descent to four parents. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module LinearMap Finset IsLocalRing Cubic Mixed

/-- The strict upper triangle has ten entries. Every eleven-dimensional
symmetric subspace therefore contains a nonzero diagonal matrix. -/
theorem diagonal_entry {k : Type*} [Field k] (P : Submodule k (Q k))
    (hr : finrank k P = 11) (hs : ∀ v ∈ P, ∀ i j, v i j = v j i) :
    ∃ v ∈ P, (∀ i j, i ≠ j → v i j = 0) ∧ ∃ c, v c c ≠ 0 := by
  have hn : ker ((upper k).domRestrict P) ≠ ⊥ := by
    intro he
    have h₁ := LinearMap.finrank_le_finrank_of_injective (ker_eq_bot.mp he)
    have h₂ : Fintype.card Upper = 10 := by decide
    rw [hr, finrank_pi, h₂] at h₁
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  have hupper (i j : Fin 5) (hij : i < j) : v.val i j = 0 :=
    congrFun (mem_ker.mp hv) ⟨(i,j),hij⟩
  have off (i j : Fin 5) (hij : i ≠ j) : v.val i j = 0 := by
    rcases lt_or_gt_of_ne hij with h|h
    · exact hupper i j h
    · exact (hs _ v.property i j).trans (hupper j i h)
  refine ⟨v.val, v.property, off, ?_⟩
  by_contra! hz
  apply hne
  apply Subtype.ext
  funext i j
  by_cases h : i = j
  · subst j
    exact hz i
  · exact off i j h

variable {F : Type*} [Field F] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)

/-- At equality the radical layer includes every pure matrix. The mixed
diagonal vanishes on every row block, so testing its c,c entry on a
diagonal matrix kills the product with the c-th graph generator. -/
theorem exceptional (s : Order.Separated (X G I)) [CharZero F] [CharZero κ]
    (ps : PureSplit T O I swap a) (hs : finrank κ (S T O I swap a) = 11)
    (hl : loss T O 2 I ≤ 11)
    (he : ∀ u ∈ Order.rad (X G I), ∀ v ∈ S T O I swap a, Band.tensor v u ∈ C G I s) :
    Exceptional G I := by
  obtain ⟨v,hv,hoff,c,hc⟩ := diagonal_entry _ hs (fun _ hv => S_symm hv)
  refine ⟨c, fun u hu r hr => ?_⟩
  have hle : (batch T O 2 I).map (block κ swap r a) ≤ edges κ := by
    apply no_squares
    have h := mixed_bound ps hr
    omega
  rw [← Module.forall_dual_apply_eq_zero_iff κ]
  intro f
  have h := hle (mixed_image G I s (he u hu v hv) r f)
  have hz := h.1 c
  change f (∑ i, bar G I i (cell swap r c) * (v i c • u)) = 0 at hz
  rw [sum_eq_single_of_mem c (mem_univ _), mul_smul_comm, mul_comm _ u,
    map_smul, smul_eq_mul] at hz
  · exact (mul_eq_zero.mp hz).resolve_left hc
  · intro i _ hi
    rw [hoff i c hi, zero_smul, mul_zero]

end PermR90P5Border.Bridge.Axis

