module

public import PermP4Grassmann.Incidence
public import Mathlib.RingTheory.Nullstellensatz

/-! Algebraically closed descent of rank incidences. For each matrix choose a
projector onto its image and an expression of the projector through the matrix.
The two matrix identities and the pivot coordinates survive every specialization
on the finitely generated coefficient algebra. -/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
namespace Descent
open Matrix Module

variable {K E : Type*} [Field K] [Field E] [Algebra K E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- A finite-type algebra over an algebraically closed field admits a rational
point as soon as it is nonzero. -/
theorem point [IsAlgClosed K] (R : Type*) [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] : Nonempty (R →ₐ[K] K) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let f : (R ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  exact ⟨f.comp (Ideal.Quotient.mkₐ K m)⟩

def entries (M : Matrix ι κ E) : Set E := Set.range (fun ij : ι × κ => M ij.1 ij.2)

omit [Field E] in
theorem entries_finite (M : Matrix ι κ E) : (entries M).Finite := Set.finite_range _

omit [Fintype ι] [Fintype κ] in
theorem lift_entries (M : Matrix ι κ E) (R : Subalgebra K E) (h : entries M ⊆ R) :
    ∃ N : Matrix ι κ R, N.map R.val.toRingHom = M :=
  ⟨Matrix.of fun i j => ⟨M i j,h ⟨(i,j),rfl⟩⟩, rfl⟩

variable [DecidableEq ι]

/-- The equation PM = M controls the rank from above, while MW = P controls
it from below. Pivot rows and zero columns fix the rank of P. -/
theorem projector (M : Matrix ι κ E) :
    ∃ (S : Finset ι) (P : Matrix ι ι E) (W : Matrix κ ι E),
      Echelon S P ∧ P * M = M ∧ M * W = P ∧ S.card = M.rank := by
  let O : ValuationSubring E := ⊤
  obtain ⟨S,B,hS,hB,hV,_⟩ := integral_echelon O (LinearMap.range M.mulVecLin)
  let P := B.map O.subtype
  have hp : Echelon S P := hB.map O.subtype
  have hW (j : ι) : ∃ v : κ → E, M.mulVec v = P.col j := by
    change P.col j ∈ LinearMap.range M.mulVecLin
    rw [← hV]
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one P j⟩
  choose W hW using hW
  refine ⟨S, P, Matrix.of (fun i j => W j i), hp, ?_, ?_, hS⟩
  · apply Matrix.mulVec_injective
    funext x
    have hm := M.mulVecLin.mem_range_self x
    rw [← hV, ← hp.ker_complement, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      sub_eq_zero, Matrix.mulVec_mulVec] at hm
    exact hm.symm
  · ext i j
    exact congrFun (hW j) i

omit [Fintype ι] in
theorem reflect_echelon {R : Subalgebra K E} {P : Matrix ι ι R} {S : Finset ι}
    (h : Echelon S (P.map R.val.toRingHom)) : Echelon S P := by
  have hj : Function.Injective R.val.toRingHom := fun _ _ h => Subtype.ext h
  constructor
  · intro i hi j
    apply hj
    rw [apply_ite R.val.toRingHom, map_one, map_zero]
    exact h.1 i hi j
  · intro j hz i
    apply hj
    rw [map_zero]
    exact h.2 j hz i

/-- Choose finitely many coefficients sufficient to preserve the exact rank
through any ring homomorphism defined on the algebra they generate. -/
theorem spread (K : Type*) [Field K] [Algebra K E] (M : Matrix ι κ E) :
    ∃ s : Set E, s.Finite ∧ ∀ R : Subalgebra K E, s ⊆ R →
      (∃ N : Matrix ι κ R, N.map R.val.toRingHom = M) ∧
      ∀ (N : Matrix ι κ R) (g : R →+* K), N.map R.val.toRingHom = M →
        (N.map g).rank = M.rank := by
  obtain ⟨S,P,W,hP,hPM,hMW,hS⟩ := projector M
  refine ⟨entries M ∪ entries P ∪ entries W,
    ((entries_finite M).union (entries_finite P)).union (entries_finite W), ?_⟩
  intro R hs
  obtain ⟨hmp, hw⟩ := Set.union_subset_iff.mp hs
  obtain ⟨hm,hp⟩ := Set.union_subset_iff.mp hmp
  obtain ⟨Q,hQ⟩ := lift_entries P R hp
  obtain ⟨D,hD⟩ := lift_entries W R hw
  refine ⟨lift_entries M R hm, ?_⟩
  intro N g hN
  have hj : Function.Injective R.val.toRingHom := fun _ _ h => Subtype.ext h
  have hq : Echelon S Q := reflect_echelon (by rw [hQ]; exact hP)
  have hqn : Q * N = N := by
    apply Matrix.map_injective hj
    change (Q * N).map R.val.toRingHom = N.map R.val.toRingHom
    rw [Matrix.map_mul,hQ,hN,hPM]
  have hnd : N * D = Q := by
    apply Matrix.map_injective hj
    change (N * D).map R.val.toRingHom = Q.map R.val.toRingHom
    rw [Matrix.map_mul,hN,hD,hQ,hMW]
  have hqg : Q.map g * N.map g = N.map g := by rw [← Matrix.map_mul,hqn]
  have hng : N.map g * D.map g = Q.map g := by rw [← Matrix.map_mul,hnd]
  rw [← hS, ← (hq.map g).rank]
  exact le_antisymm ((congrArg Matrix.rank hqg.symm).le.trans (rank_mul_le_left _ _))
    ((congrArg Matrix.rank hng.symm).le.trans (rank_mul_le_left _ _))

omit [DecidableEq ι] [Algebra K E] in
theorem nullity_eq {A : Matrix ι ι K} {B : Matrix ι ι E} (h : A.rank = B.rank) :
    finrank K A.mulVecLin.ker = finrank E B.mulVecLin.ker := by
  apply Nat.add_left_cancel (n := A.rank)
  calc
    A.rank + finrank K A.mulVecLin.ker = Fintype.card ι :=
      A.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi K)
    _ = B.rank + finrank E B.mulVecLin.ker :=
      (B.mulVecLin.finrank_range_add_finrank_ker.trans (finrank_pi E)).symm
    _ = A.rank + finrank E B.mulVecLin.ker := by rw [h]

end Descent

open Matrix Descent Module

variable {K E : Type*} [Field K] [Field E] [IsAlgClosed K]
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq α] [DecidableEq β]

/-- Exact nullities and the bound on the projected matrix descend together
through a single rational point of the coefficient algebra. -/
theorem incidence_descent (φ : K →+* E) {M : Matrix (ι × α) (κ × β) K} {d e r : ℕ}
    (h : M.map φ ∈ incidence E d e r) : M ∈ incidence K d e r := by
  let := φ.toAlgebra
  obtain ⟨A,B,hA,hB,hC⟩ := h
  obtain ⟨s,hs,ha⟩ := spread K A
  obtain ⟨t,ht,hb⟩ := spread K B
  obtain ⟨u,hu,hc⟩ := spread K (cut A B (M.map φ))
  let R := Algebra.adjoin K (s ∪ t ∪ u)
  have : Algebra.FiniteType K R :=
    Algebra.FiniteType.adjoin_of_finite ((hs.union ht).union hu)
  obtain ⟨g⟩ := point (K := K) R
  have hsub : s ∪ t ∪ u ⊆ R := Algebra.subset_adjoin
  obtain ⟨hst,hu'⟩ := Set.union_subset_iff.mp hsub
  obtain ⟨hs',ht'⟩ := Set.union_subset_iff.mp hst
  obtain ⟨⟨P,hP⟩,hpr⟩ := ha R hs'
  obtain ⟨⟨Q,hQ⟩,hqr⟩ := hb R ht'
  let N := M.map (algebraMap K R)
  have hN : N.map R.val.toRingHom = M.map φ := rfl
  have hNg : N.map g.toRingHom = M := by
    ext i j
    exact g.commutes (M i j)
  refine ⟨P.map g.toRingHom, Q.map g.toRingHom,
    (nullity_eq (hpr P g.toRingHom hP)).trans hA,
    (nullity_eq (hqr Q g.toRingHom hQ)).trans hB, ?_⟩
  have hcut : (cut P Q N).map R.val.toRingHom = cut A B (M.map φ) := by
    rw [cut_map, hP, hQ, hN]
  have hr := (hc R hu').2 (cut P Q N) g.toRingHom hcut
  rw [cut_map, hNg] at hr
  exact hr.le.trans hC

end PermP4Grassmann
