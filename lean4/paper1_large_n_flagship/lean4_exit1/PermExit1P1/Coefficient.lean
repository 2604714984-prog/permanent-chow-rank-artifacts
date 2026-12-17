module

public import PermExit1P1.Stack

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {I J : Type} [Fintype I] [Fintype J]

theorem energyPair (z : I → ℂ) : star z ⬝ᵥ z = (energy z:ℂ) := by
  simp [energy,dotProduct,Complex.conj_mul']

theorem psdContract [DecidableEq J] (M : Matrix I J ℂ) (h : (1-Mᴴ*M).PosSemidef) :
    contractive M := by
  intro z
  have ha := h.dotProduct_mulVec_nonneg z
  rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
    ← star_mulVec,energyPair,energyPair,sub_nonneg] at ha
  exact_mod_cast ha

theorem contractStar (M : Matrix I J ℂ) (h : contractive M) : contractive (M.map star) := by
  intro z
  have he : M.map star *ᵥ z = star (M *ᵥ star z) := by
    ext i
    simp [mulVec,dotProduct,star_sum,mul_comm]
  rw [he]
  simpa [energy] using h (star z)

namespace SpectralData
variable {N D j : ℕ} {c : ℝ} (S : SpectralData N D j c)

theorem coefficient :
    contractive S.u ∧ contractive S.uᴴ ∧ contractive S.Q ∧ contractive S.Qᵀ := by
  have h1 : contractive S.uᴴ := psdContract _ (by rw [conjTranspose_conjTranspose];exact S.contraction)
  have he := S.contraction.conjTranspose_mul_mul_same S.u
  have h2 := (posSemidef_conjTranspose_mul_self (1-S.uᴴ*S.u)).add he
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at h2
  have eq : (1-S.uᴴ*S.u)*(1-S.uᴴ*S.u)+ S.uᴴ*(1-S.u*S.uᴴ)*S.u =
      1-S.uᴴ*S.u := by
    rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [eq] at h2
  have h3 := psdContract S.u h2
  have h4 : contractive S.Q := by
    intro z
    rw [Q,← mulVec_mulVec]
    exact (h3 _).trans (h1 _)
  refine ⟨h3,h1,h4,?_⟩
  have hh : S.Qᵀ = S.Q.map star := by
    ext a b
    simpa [conjTranspose_apply] using
      congrArg star (congrArg (fun M : LayerOp N D => M a b) S.Qpos.isHermitian)
  rw [hh]
  exact contractStar _ h4

end SpectralData

end Perm86.P1
