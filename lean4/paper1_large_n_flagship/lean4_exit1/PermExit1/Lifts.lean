module

public import PermExit1.F1

/-! The two full lifts are taken inside their own domains and then included in the layer. -/
@[expose] public section
noncomputable section
namespace PermExit1

open LinearMap Module

variable {K : Type*} [Field K]

section Preimage

variable {V : Type*} [AddCommGroup V] [Module K V] (A R : Submodule K V)
  (S : Submodule K (↥A ⧸ R.comap A.subtype))

def fullLift : Submodule K V := (S.comap (R.comap A.subtype).mkQ).map A.subtype

theorem root_le_fullLift (h : R ≤ A) : R ≤ fullLift A R S := by
  intro u hu
  refine ⟨⟨u, h hu⟩, ?_, rfl⟩
  let x : A := ⟨u, h hu⟩
  change (R.comap A.subtype).mkQ x ∈ S
  have hx : x ∈ R.comap A.subtype := hu
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
  exact S.zero_mem

theorem fullLift_dim [FiniteDimensional K V] (h : R ≤ A) :
    finrank K (fullLift A R S) = finrank K S + finrank K R := by
  let N := R.comap A.subtype
  have e := restrict_rank_add N.mkQ (S.comap N.mkQ)
  rw [rk, range_domRestrict, Submodule.map_comap_eq_of_surjective N.mkQ_surjective,
    inf_eq_right.mpr (ker_le_comap _), Submodule.ker_mkQ] at e
  have hr : finrank K N = finrank K R := by
    rw [← A.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr h]
  rw [fullLift, A.finrank_map_subtype_eq, ← hr]
  exact e.symm

end Preimage

inductive RootSide
  | inSide
  | outSide

variable {n : ℕ} (L : Parent K n) (j : ℕ) (hj : j ≤ n)

def root : RootSide → Submodule K (Layer K (Fin n) j)
  | .inSide => inner L j hj
  | .outSide => outer L j hj

def liftIn (S : Submodule K (Qi L j hj)) :=
  fullLift (Phi L j hj) (inner L j hj) S

def liftOut (S : Submodule K (Qi L j hj)) :=
  fullLift (outSpace L j hj) (outer L j hj) (S.map (roots_quot L j hj).toLinearMap)

def lift (ρ : RootSide) (S : Submodule K (Qi L j hj)) : Submodule K (Layer K (Fin n) j) :=
  match ρ with
  | .inSide => liftIn L j hj S
  | .outSide => liftOut L j hj S

theorem preimageLift (ρ : RootSide) (S : Submodule K (Qi L j hj)) :
    finrank K (lift L j hj ρ S) = finrank K S + finrank K (root L j hj ρ) := by
  cases ρ with
  | inSide => exact fullLift_dim _ _ S inf_le_left
  | outSide =>
    have e := S.equivMapOfInjective (roots_quot L j hj).toLinearMap (roots_quot L j hj).injective
    exact (fullLift_dim (outSpace L j hj) (outer L j hj) _ le_sup_right).trans
      (congrArg (· + finrank K (outer L j hj)) e.finrank_eq.symm)

theorem root_le_lift (ρ : RootSide) (S : Submodule K (Qi L j hj)) :
    root L j hj ρ ≤ lift L j hj ρ S := by
  cases ρ with
  | inSide => exact root_le_fullLift _ _ S inf_le_left
  | outSide => exact root_le_fullLift (outSpace L j hj) (outer L j hj) _ le_sup_right

theorem phi_mem_lift (ρ : RootSide) (S : Submodule K (Qi L j hj))
    (a : Op K n j) (ha : read L j hj a ∈ S) : phi L j hj a ∈ lift L j hj ρ S := by
  cases ρ with
  | inSide => exact ⟨(phi L j hj).rangeRestrict a, ha, rfl⟩
  | outSide =>
    let u := (phi L j hj).rangeRestrict a
    have hu : u.val ∈ outSpace L j hj := (show Phi L j hj ≤ outSpace L j hj from
      le_sup_left) u.property
    exact ⟨⟨u.val, hu⟩, ⟨read L j hj a, ha, roots_quot_mk L j hj u⟩, rfl⟩

/-- In either branch a representative is determined only up to its own radical. -/
theorem mem_lift (ρ : RootSide) (S : Submodule K (Qi L j hj)) (u : Layer K (Fin n) j) :
    u ∈ lift L j hj ρ S ↔
      ∃ a : Op K n j, read L j hj a ∈ S ∧ u - phi L j hj a ∈ root L j hj ρ := by
  constructor
  · cases ρ with
    | inSide =>
      rintro ⟨⟨_, a, rfl⟩, ha, rfl⟩
      exact ⟨a, ha, by rw [Submodule.subtype_apply, sub_self]; exact Submodule.zero_mem _⟩
    | outSide =>
      rintro ⟨x, hx, rfl⟩
      obtain ⟨y, hy, e⟩ := hx
      obtain ⟨a, rfl⟩ := read_surj L j hj y
      refine ⟨a, hy, ?_⟩
      let z := (phi L j hj).rangeRestrict a
      have eq := e.symm.trans (roots_quot_mk L j hj z)
      exact (Submodule.Quotient.eq (outRad L j hj)).mp eq
  · rintro ⟨a, ha, hu⟩
    have h := (lift L j hj ρ S).add_mem (root_le_lift L j hj ρ S hu)
      (phi_mem_lift L j hj ρ S a ha)
    rwa [sub_add_cancel] at h

theorem multiplyLift (hn : 2 ≤ n) (h : j+2 ≤ n) (ρ : RootSide)
    (S : Submodule K (Qi L j hj)) (T : Submodule K (Qi L (j+2) h))
    (hm : ∀ a, read L j hj a ∈ S → ∀ Q ∈ J_phys K n hn, read L (j+2) h (mulOp a Q) ∈ T) :
    ∀ u ∈ lift L j hj ρ S, ∀ v ∈ J_i L hn, layerMul u v ∈ lift L (j+2) h ρ T := by
  rintro u hu _ ⟨Q, hQ, rfl⟩
  obtain ⟨a, ha, hr⟩ := (mem_lift L j hj ρ S u).mp hu
  apply (mem_lift L (j+2) h ρ T _).mpr
  refine ⟨mulOp a Q, hm a ha Q hQ, ?_⟩
  rw [phi_mul, ← LinearMap.sub_apply, ← map_sub]
  have hq : phi L 2 hn Q ∈ Phi L 2 hn := mem_range_self _ _
  cases ρ with
  | inSide => exact inner_stable L j hj h _ _ hr hq
  | outSide => exact outer_stable L j hj h _ _ hr hq

end PermExit1
