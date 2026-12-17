module

public import PermExit1P2.GBase
public import PermExit1P2.TinyBoard
public import PermExit1P2.Column

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Module LinearMap
universe u
variable {K : Type u} [Field K] {n j k : ℕ}

def coords (K : Type u) [Field K] (n j : ℕ) :
    PermExit1.Op K n j ≃ₗ[K] Tiny.Op K (finrank K (PermExit1.Op K n j)) :=
  (Module.finBasis K (PermExit1.Op K n j)).equivFun

def cells (K : Type u) [Field K] (n : ℕ) :
    Tiny.First K n ≃ₗ[K] PermExit1.Op K n 1 := PermExit1.linear K n

def symbolProduct {ι : Type} (j : ℕ)
    (e : (ι → K) ≃ₗ[K] PermExit1.Op K n k) :
    (ι → K) →ₗ[K] Tiny.Op K (finrank K (PermExit1.Op K n j)) →ₗ[K]
      Tiny.Op K (finrank K (PermExit1.Op K n (j+k))) :=
  LinearMap.mk₂ K (fun x y => coords K n (j+k)
    (PermExit1.mulOp ((coords K n j).symm y) (e x)))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp) (fun _ _ _ => by simp)

def firstProduct (K : Type u) [Field K] (n j : ℕ) :=
  symbolProduct (j+1) (cells K n)

def quadProduct (K : Type u) [Field K] (n j : ℕ) :=
  symbolProduct j (coords K n 2).symm

def quadSpace (K : Type u) [Field K] (n : ℕ) (n2 : 2 ≤ n) :=
  (PermExit1.J_phys K n n2).map (coords K n 2).toLinearMap

def slotImage (L : Parent K n) (j : ℕ) (h : j ≤ n) :
    Tiny.Op K (finrank K (PermExit1.Op K n j)) →ₗ[K] Layer K n j :=
  (PermExit1.phi L j h).comp (coords K n j).symm.toLinearMap

variable [CharZero K]

theorem slotRange (L : Parent K n) (j : ℕ) (h : j ≤ n) :
    range (slotImage L j h) = (bridge K n).phi L j := by
  change range (slotImage L j h) = if u : j ≤ n then PermExit1.Phi L j u else ⊥
  rw [dite_eq_left h,slotImage,range_comp,LinearEquiv.range,Submodule.map_top]

theorem detectProduct (a : PermExit1.Op K n k) (p : PermExit1.Hom K n (j+k))
    (h : ∀ b : PermExit1.Op K n j,
      MvPolynomial.constantCoeff (PermExit1.act (PermExit1.mulOp b a).val p.val) = 0) :
    PermExit1.act a.val p.val = 0 := by
  have hh := PermExit1.act_homogeneous (by omega : k ≤ j+k) a p
  rw [Nat.add_sub_cancel] at hh
  let q : PermExit1.Hom K n j := ⟨_,hh⟩
  have hz : q = 0 := by
    apply (PermExit1.act_detect q).mp
    intro b
    change MvPolynomial.constantCoeff (PermExit1.act b.val (PermExit1.act a.val p.val)) = 0
    rw [← PermExit1.act_mul]
    exact h b
  exact congrArg Subtype.val hz

theorem columns (L : Parent K n) (_n2 : 2 ≤ n) : ColumnLaws (bridge K n) L := by
  constructor
  · intro k hk y hy T _
    change y ∈ (if h : k ≤ n then PermExit1.Phi L k h else ⊥) at hy
    rw [dite_eq_left hk] at hy
    obtain ⟨a,rfl⟩ := hy
    let lin := (PermExit1.opSpace K n 1).subtype.comp (cells K n).toLinearMap
    let f : PermExit1.Poly K n →ₗ[K] K :=
      { toFun := fun p => MvPolynomial.constantCoeff (PermExit1.act a.val p)
        map_add' := by intros; simp
        map_smul' := by intros; simp [MvPolynomial.constantCoeff_smul] }
    refine ⟨f.comp ((LinearMap.mulRight K (∏ t ∈ T, lin (L t))).comp lin),?_⟩
    intro i hi h
    rw [PermExit1.phi_eval]
    dsimp only
    rw [Finset.prod_insert hi]
    rfl
  · intro j hj
    change dim (PermExit1.outer L j hj) +
      dim (if h : n-j ≤ n then PermExit1.Phi L (n-j) h else ⊥) = _
    rw [dite_eq_left (Nat.sub_le ..),add_comm]
    unfold dim
    exact_mod_cast PermExit1.outer_rank L j hj

end Perm86.P2.Ground
