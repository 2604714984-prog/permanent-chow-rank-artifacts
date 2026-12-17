module
public import PermAllN.Wave93.Polarize

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def cost (X B : Submodule K V) := finrank K ↥(X ⊔ B) - finrank K B

theorem cost_add (X B : Submodule K V) :
    cost X B + finrank K B = finrank K ↥(X ⊔ B) :=
  Nat.sub_add_cancel (Submodule.finrank_mono le_sup_right)

theorem cost_mono {X Z : Submodule K V} (h : X ≤ Z) (B : Submodule K V) :
    cost X B ≤ cost Z B :=
  Nat.sub_le_sub_right (Submodule.finrank_mono (sup_le_sup h le_rfl)) _

theorem cost_zero {X B : Submodule K V} : cost X B = 0 ↔ X ≤ B := by
  constructor
  · intro h
    have e := cost_add X B
    rw [h,zero_add] at e
    exact sup_eq_right.mp (Submodule.eq_of_le_of_finrank_le le_sup_right e.ge).symm
  · intro h
    rw [cost,sup_eq_right.mpr h,Nat.sub_self]

theorem cost_rank (X B : Submodule K V) :
    cost X B = rk (B.mkQ.domRestrict X) := by
  have h := restrict_rank B.mkQ X
  rw [Submodule.ker_mkQ] at h
  have := Submodule.finrank_sup_add_finrank_inf_eq X B
  unfold cost
  omega

theorem cost_pull (X B : Submodule K V) (f : Module.End K V) :
    cost X (B.comap f) = cost (X.map f) B := by
  have a := restrict_rank (B.mkQ.comp f) X
  rw [ker_comp,Submodule.ker_mkQ] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq X (B.comap f)
  have h : LinearMap.range ((B.mkQ.comp f).domRestrict X) =
      LinearMap.range (B.mkQ.domRestrict (X.map f)) := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨_,⟨x.val,x.property,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨_,⟨x,hx,rfl⟩⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [cost_rank (X.map f)]
  unfold cost rk at *
  rw [h] at a
  omega

theorem cost_split {X D : Submodule K V} (h : D ≤ X) (B : Submodule K V) :
    cost D B + cost X (D ⊔ B) = cost X B := by
  have a := cost_add D B
  have b := cost_add X (D ⊔ B)
  rw [← sup_assoc,sup_eq_left.mpr h] at b
  have := cost_add X B
  omega

theorem cost_anti (X : Submodule K V) {B D : Submodule K V} (h : B ≤ D) :
    cost X D ≤ cost X B := by
  have a := Submodule.finrank_sup_add_finrank_inf_eq X B
  have b := Submodule.finrank_sup_add_finrank_inf_eq X D
  have := Submodule.finrank_mono (show X ⊓ B ≤ X ⊓ D from inf_le_inf le_rfl h)
  unfold cost
  omega

omit [FiniteDimensional K V] in
theorem cost_le {X B : Submodule K V} (h : B ≤ X) :
    cost X B = finrank K X - finrank K B := by rw [cost,sup_eq_left.mpr h]

end PermAllN.Wave93
