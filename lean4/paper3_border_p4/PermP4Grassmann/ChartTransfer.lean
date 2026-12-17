module

public import PermP4Grassmann.Incidence
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Rank depends only on the two kernels, so the generic quotients can
be replaced by integral quotients in Grassmannian charts. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Matrix Module LinearMap IsLocalRing

variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]
variable {K : Type*} [Field K] {d e r : ℕ}

omit [DecidableEq ι] in
theorem slot_mul (A B : Matrix ι ι K) :
    slot α (A * B) = slot α A * slot α B := by
  ext i j
  simp [slot, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel]

theorem quotient_factor {A C : Matrix ι ι K} (h : A.mulVecLin.ker ≤ C.mulVecLin.ker) :
    ∃ D : Matrix ι ι K, C = D * A := by
  let f := A.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := g.exists_extend
  refine ⟨C * toMatrix' t, ?_⟩
  apply Matrix.toLin'.injective
  rw [toLin'_mul, toLin'_mul, toLin'_toMatrix']
  apply LinearMap.ext
  intro x
  have e : f (t (f x)) = f x := by
    have e1 : t (f x) = g (f.rangeRestrict x) := LinearMap.congr_fun ht (f.rangeRestrict x)
    rw [e1]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (f.rangeRestrict x))
  have z : x - t (f x) ∈ f.ker := mem_ker.mpr (by rw [map_sub,e,sub_self])
  have y := mem_ker.mp (h z)
  rw [map_sub,sub_eq_zero] at y
  exact y

theorem cut_rank_mono {A C : Matrix ι ι K} {B D : Matrix κ κ K}
    (M : Matrix (ι × α) (κ × β) K)
    (ha : A.mulVecLin.ker ≤ C.mulVecLin.ker)
    (hb : B.mulVecLin.ker ≤ D.mulVecLin.ker) :
    (cut C D M).rank ≤ (cut A B M).rank := by
  obtain ⟨U,rfl⟩ := quotient_factor ha
  obtain ⟨V,rfl⟩ := quotient_factor hb
  have e : cut (U * A) (V * B) M = slot α U * cut A B M * (slot β V)ᵀ := by
    simp only [cut,slot_mul,transpose_mul,Matrix.mul_assoc]
  rw [e]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem cut_rank_eq {A C : Matrix ι ι K} {B D : Matrix κ κ K}
    (M : Matrix (ι × α) (κ × β) K)
    (ha : A.mulVecLin.ker = C.mulVecLin.ker)
    (hb : B.mulVecLin.ker = D.mulVecLin.ker) :
    (cut C D M).rank = (cut A B M).rank :=
  Nat.le_antisymm (cut_rank_mono M ha.le hb.le) (cut_rank_mono M ha.ge hb.ge)

theorem quotient_chart (O : ValuationSubring K) (A : Matrix ι ι K) :
    ∃ C : Matrix ι ι O, (C.map O.subtype).mulVecLin.ker = A.mulVecLin.ker ∧
      finrank (ResidueField O) (C.map (residue O)).mulVecLin.ker = finrank K A.mulVecLin.ker := by
  obtain ⟨S,B,_,hB,hV,hres⟩ := integral_echelon O A.mulVecLin.ker
  refine ⟨1 - B, ?_, ?_⟩
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      (hB.map O.subtype).ker_complement, hV]
  · rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _),
      (hB.map (residue O)).ker_complement]
    exact hres

theorem specialize_incidence (O : ValuationSubring K) (P : Matrix (ι × α) (κ × β) O)
    (h : P.map O.subtype ∈ incidence K d e r) :
    P.map (residue O) ∈ incidence (ResidueField O) d e r := by
  obtain ⟨A,B,ha,hb,hM⟩ := h
  obtain ⟨C,hC,hc⟩ := quotient_chart O A
  obtain ⟨D,hD,hd⟩ := quotient_chart O B
  refine ⟨C.map (residue O),D.map (residue O),hc.trans ha,hd.trans hb,?_⟩
  have h := rank_residue_le O (cut C D P)
  rw [cut_map,cut_map,cut_rank_eq _ hC.symm hD.symm] at h
  exact h.trans hM

end PermP4Grassmann
