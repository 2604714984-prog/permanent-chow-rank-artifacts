module

public import PermExit1.BridgeLinear
public import PermExit1.F2

@[expose] public section
noncomputable section
namespace PermExit1.Bridge
open Module LinearMap

variable {F E I J H : Type*} [Field F] [Field E] [Fintype I] [Fintype J] [Fintype H]

/-- Both restrictions, contact and the joint rank use the same two kernels. -/
def profile {X Y Z : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [AddCommGroup Z] [Module F Z] (B : X →ₗ[F] Y) (C : X →ₗ[F] Z) :=
  (rk B, rk C, rk (stack B C), contact B C, rk (B.domRestrict (ker C)),
    rk (C.domRestrict (ker B)))

theorem profile_eq {X Y Z : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (B : X →ₗ[F] Y) (C : X →ₗ[F] Z) :
    profile B C =
      let r := finrank F X - finrank F ↥(ker B ⊓ ker C)
      (rk B, rk C, r, rk B + rk C - r, r - rk C, r - rk B) := by
  have h := (stack B C).finrank_range_add_finrank_ker
  rw [show ker (stack B C) = _ from ker_prod B C] at h
  have hc := trueContact B C
  obtain ⟨u,v⟩ := joinRank B C
  have hr : rk (stack B C) = finrank F X - finrank F ↥(ker B ⊓ ker C) :=
    Nat.eq_sub_of_add_eq h
  have ht : contact B C = rk B + rk C - rk (stack B C) := Nat.eq_sub_of_add_eq hc
  have hu : rk (C.domRestrict (ker B)) = rk (stack B C) - rk B := by omega
  have hv : rk (B.domRestrict (ker C)) = rk (stack B C) - rk C := by omega
  simp only [profile, ← hr, ht, hu, hv]

theorem profileExt (σ : F →+* E) (B : Matrix J I F) (C : Matrix H I F) :
    profile (B.map σ).mulVecLin (C.map σ).mulVecLin = profile B.mulVecLin C.mulVecLin := by
  rw [profile_eq, profile_eq, ← kerExt, ← kerExt, ← meetExt, dimExt, finrank_pi, finrank_pi]
  rw [show rk (B.map σ).mulVecLin = rk B.mulVecLin from rankMap σ B,
    show rk (C.map σ).mulVecLin = rk C.mulVecLin from rankMap σ C]

/- A coordinate presentation may compress output to its actual range. -/
omit [Fintype J] [Fintype H] in
theorem profilePresentation {X Y Z : Type*} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (B : X →ₗ[F] Y) (C : X →ₗ[F] Z) (e : (I → F) ≃ₗ[F] X)
    (P : Matrix J I F) (Q : Matrix H I F)
    (hb : ∀ x, P.mulVecLin x = 0 ↔ B (e x) = 0) (hc : ∀ x, Q.mulVecLin x = 0 ↔ C (e x) = 0) :
    profile B C = profile P.mulVecLin Q.mulVecLin := by
  have hB := rank_transfer e.toLinearMap B P.mulVecLin e.surjective (fun x ↦ (hb x).symm)
  have hC := rank_transfer e.toLinearMap C Q.mulVecLin e.surjective (fun x ↦ (hc x).symm)
  have hBC := rank_transfer e.toLinearMap (stack B C) (stack P.mulVecLin Q.mulVecLin)
    e.surjective (by
        intro x
        rw [Prod.ext_iff, Prod.ext_iff]
        exact and_congr (hb x).symm (hc x).symm)
  have t := trueContact B C
  have t' := trueContact P.mulVecLin Q.mulVecLin
  obtain ⟨u,v⟩ := joinRank B C
  obtain ⟨u',v'⟩ := joinRank P.mulVecLin Q.mulVecLin
  simp only [profile, Prod.mk.injEq]
  omega

theorem readingsTransport {n j : ℕ} {ι : Type*} {L : ι → Parent F n} {hn : 2 ≤ n}
    (a : EvalFamily L hn) (D : Finset ι) (hj : j ≤ n)
    (e : (I → F) ≃ₗ[F] a.columns j) (P : Matrix J I F) (Q : Matrix H I F)
    (hb : ∀ x, P.mulVecLin x = 0 ↔ readings a D j hj (e x) = 0)
    (hc : ∀ x, Q.mulVecLin x = 0 ↔ targetRead a j hj (e x) = 0) (σ : F →+* E) :
    profile (readings a D j hj) (targetRead a j hj) =
      profile (P.map σ).mulVecLin (Q.map σ).mulVecLin :=
  (profilePresentation _ _ e P Q hb hc).trans (profileExt σ P Q).symm

end PermExit1.Bridge
