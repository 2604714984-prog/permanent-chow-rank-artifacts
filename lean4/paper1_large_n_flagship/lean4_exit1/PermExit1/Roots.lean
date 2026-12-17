module

public import PermExit1.Slots
public import PermExit1.CommonRank

/-! The two radicals live in the whole subset layer. Their quotients use different domains. -/
@[expose] public section
noncomputable section
namespace PermExit1

open LinearMap Module Finset

variable {K : Type*} [Field K] {n k : ℕ} (L : Parent K n) (j : ℕ) (hj : j ≤ n)

def outer := ker ((top (K := K) hj).compl₂ (Phi L (n-j) (Nat.sub_le n j)).subtype)
def inner := Phi L j hj ⊓ outer L j hj
abbrev inRad := (inner L j hj).comap (Phi L j hj).subtype
abbrev outSpace := Phi L j hj ⊔ outer L j hj
abbrev outRad := (outer L j hj).comap (outSpace L j hj).subtype
abbrev Qi := ↥(Phi L j hj) ⧸ inRad L j hj
abbrev Qo := ↥(outSpace L j hj) ⧸ outRad L j hj
def Htrue := finrank K (Qi L j hj)

def read : Op K n j →ₗ[K] Qi L j hj :=
  (inRad L j hj).mkQ.comp (phi L j hj).rangeRestrict

theorem read_surj : Function.Surjective (read L j hj) :=
  (inRad L j hj).mkQ_surjective.comp (range_eq_top.mp (phi L j hj).range_rangeRestrict)

def roots_quot : Qi L j hj ≃ₗ[K] Qo L j hj :=
  quotientInfEquivSupQuotient (Phi L j hj) (outer L j hj)

theorem roots_quot_mk (u : Phi L j hj) :
    roots_quot L j hj ((inRad L j hj).mkQ u) =
      (outRad L j hj).mkQ ⟨u.val, (show Phi L j hj ≤ outSpace L j hj from le_sup_left) u.property⟩ :=
  rfl

theorem Htrue_add_inner :
    Htrue L j hj + finrank K (inner L j hj) = finrank K (Phi L j hj) := by
  have h := (inRad L j hj).finrank_quotient_add_finrank
  have r : finrank K (inRad L j hj) = finrank K (inner L j hj) := by
    rw [← (Phi L j hj).finrank_map_subtype_eq, inRad, Submodule.map_comap_subtype,
      inf_eq_right.mpr (show inner L j hj ≤ Phi L j hj from inf_le_left)]
  rw [r] at h
  exact h

theorem mem_outer (u : Layer K (Fin n) j) :
    u ∈ outer L j hj ↔ ∀ v : Phi L (n-j) (Nat.sub_le n j), top hj u v.val = 0 := by
  rw [outer, mem_ker, LinearMap.ext_iff]
  rfl

theorem mem_outer_mul (h : j + k = n) (u : Layer K (Fin n) j) :
    u ∈ outer L j hj ↔ ∀ a : Op K n k, sqMul (embedLayer u) (slotMap L a.val) univ = 0 := by
  have e : k = n - j := by omega
  subst k
  rw [mem_outer]
  constructor
  · intro hu a
    have ha := hu ⟨_, LinearMap.mem_range_self (phi L (n-j) (Nat.sub_le n j)) a⟩
    rwa [top_eq_mul, embed_phi] at ha
  · rintro hu ⟨_, a, rfl⟩
    rw [top_eq_mul, embed_phi]
    exact hu a

theorem read_ker [CharZero K] : ker (read L j hj) = Ann (term L) j hj := by
  ext a
  rw [mem_ker, read, comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    inRad, Submodule.mem_comap, inner, Submodule.mem_inf, Submodule.subtype_apply]
  change (phi L j hj a ∈ Phi L j hj ∧ phi L j hj a ∈ outer L j hj) ↔ _
  rw [and_iff_right
      (show phi L j hj a ∈ Phi L j hj from mem_range_self _ _)]
  rw [mem_outer_mul L j hj (Nat.add_sub_of_le hj), Ann, mem_ker, flip_apply, ← act_detect]
  apply forall_congr'
  intro b
  change sqMul (embedLayer (phi L j hj a)) (slotMap L b.val) univ = 0 ↔ _
  rw [embed_phi, ← slotMap_mul, slotMap_apply, mul_comm, act_mul, diff_val]
  rfl

def restrictedTop : Phi L j hj →ₗ[K] Phi L (n-j) (Nat.sub_le n j) →ₗ[K] K :=
  ((top hj).compl₂ (Phi L (n-j) (Nat.sub_le n j)).subtype).domRestrict (Phi L j hj)

theorem restricted_ker : inRad L j hj = ker (restrictedTop L j hj) := by
  ext u
  change (u.val ∈ Phi L j hj ∧ u.val ∈ outer L j hj) ↔ _
  rw [and_iff_right u.property]
  rfl

theorem restricted_ker_flip :
    inRad L (n-j) (Nat.sub_le n j) = ker (restrictedTop L j hj).flip := by
  ext v
  change (v.val ∈ Phi L (n-j) _ ∧ v.val ∈ outer L (n-j) _) ↔ _
  rw [and_iff_right v.property, mem_outer_mul L (n-j) _ (Nat.sub_add_cancel hj), mem_ker,
    LinearMap.ext_iff]
  change _ ↔ ∀ u : Phi L j hj, top hj u.val v.val = 0
  constructor
  · rintro hv ⟨_, a, rfl⟩
    rw [top_eq_mul, embed_phi, sqMul_comm]
    exact hv a
  · intro hv a
    have ha := hv ⟨_, mem_range_self (phi L j hj) a⟩
    rwa [top_eq_mul, embed_phi, sqMul_comm] at ha

/-- The value on each pair of representatives is part of the conclusion. -/
theorem pair_true :
    ∃ e : Qi L j hj ≃ₗ[K] Dual K (Qi L (n-j) (Nat.sub_le n j)),
      ∀ (u : Phi L j hj) (v : Phi L (n-j) (Nat.sub_le n j)),
        e ((inRad L j hj).mkQ u) ((inRad L (n-j) (Nat.sub_le n j)).mkQ v) =
          top hj u.val v.val :=
  descendPair (restrictedTop L j hj) _ _ (restricted_ker L j hj) (restricted_ker_flip L j hj)

theorem Htrue_complement : Htrue L (n-j) (Nat.sub_le n j) = Htrue L j hj := by
  obtain ⟨e, _⟩ := pair_true L j hj
  exact (e.finrank_eq.trans Subspace.dual_finrank_eq).symm

theorem phi_mem_mul (h : j + k ≤ n) (u : Layer K (Fin n) j)
    (v : Layer K (Fin n) k) (hu : u ∈ Phi L j hj) (hv : v ∈ Phi L k (by omega)) :
    layerMul u v ∈ Phi L (j+k) h := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  exact ⟨mulOp a b, phi_mul L h a b⟩

theorem outer_stable (h : j + k ≤ n) (u : Layer K (Fin n) j)
    (v : Layer K (Fin n) k) (hu : u ∈ outer L j hj) (hv : v ∈ Phi L k (by omega)) :
    layerMul u v ∈ outer L (j+k) h := by
  obtain ⟨b, rfl⟩ := hv
  rw [mem_outer_mul L (j+k) h (Nat.add_sub_of_le h)]
  intro a
  rw [embedLayer_layerMul, embed_phi, sqMul_assoc, ← slotMap_mul]
  exact (mem_outer_mul L j hj (k := k + (n-(j+k))) (by omega) u).mp hu (mulOp b a)

theorem inner_stable (h : j + k ≤ n) (u : Layer K (Fin n) j)
    (v : Layer K (Fin n) k) (hu : u ∈ inner L j hj) (hv : v ∈ Phi L k (by omega)) :
    layerMul u v ∈ inner L (j+k) h :=
  ⟨phi_mem_mul L j hj h u v hu.1 hv, outer_stable L j hj h u v hu.2 hv⟩

theorem root_stable (h : j < n) (v : Layer K (Fin n) 1) (hv : v ∈ Phi L 1 (by omega)) :
    (∀ u ∈ outer L j h.le, layerMul u v ∈ outer L (j+1) h) ∧
    (∀ u ∈ inner L j h.le, layerMul u v ∈ inner L (j+1) h) :=
  ⟨fun u hu => outer_stable L j h.le h u v hu hv, fun u hu => inner_stable L j h.le h u v hu hv⟩

def J_i (n2 : 2 ≤ n) := (J_phys K n n2).map (phi L 2 n2)

end PermExit1
