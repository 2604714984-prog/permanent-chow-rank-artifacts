module

public import PermExit1.F3Factor
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset Module LinearMap Polynomial

variable {K : Type*} [Field K] {m s q : ℕ}

theorem factorAt [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q)
    (M : Matrix (Fin m) (Fin q) K[X]) :
    ∃ u : Kˣ, (squareAdj hq hm M).det = C (u : K) *
      ∏ A : Sub (Fin m) q, (subsetRows A M).det ^ catalan s := by
  let σ := MvPolynomial.eval₂Hom (C : K →+* K[X]) (fun a : Fin m × Fin q ↦ M a.1 a.2)
  obtain ⟨u,hu⟩ := adj_factor K hq hm
  have he := congrArg σ hu
  have hv : (genericMatrix K m q).map σ = M := by
    ext i j : 1
    simp [genericMatrix,σ]
  have ht (A : Sub (Fin m) q) : σ (minor K A) = (subsetRows A M).det := by
    rw [minor,RingHom.map_det]
    change (subsetRows A ((genericMatrix K m q).map σ)).det = _
    rw [hv]
  rw [RingHom.map_det,mapAdj,hv,map_mul,map_prod] at he
  simp_rw [map_pow,ht] at he
  exact ⟨u,by rwa [show σ (MvPolynomial.C (u:K)) = C (u:K) from
    MvPolynomial.eval₂Hom_C _ _ _] at he⟩

theorem originBound {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I K[X]) (h : A.det ≠ 0) :
    finrank K (ker ((evalRingHom 0).mapMatrix A).mulVecLin) ≤ A.det.natTrailingDegree := by
  have hg : clears (evalRingHom (0:K)) := by
    intro J _ _ V
    refine ⟨1,(C : K →+* K[X]).mapMatrix V,one_ne_zero,?_⟩
    rw [one_smul]
    ext i j
    simp [RingHom.mapMatrix_apply]
  have hk (p : K[X]) : evalRingHom 0 p = 0 ↔ X ∣ p := by
    rw [X_dvd_iff,coeff_zero_eq_eval_zero];rfl
  have hd := detPower A _ prime_X _ hk hg
  by_contra! he
  exact (coeff_natTrailingDegree_ne_zero.mpr h) (X_pow_dvd_iff.mp hd _ he)

theorem orderProduct {I : Type*} (U : Finset I) (P : I → K[X]) (h : ∀ i, P i ≠ 0) (d : ℕ) :
    (∏ i ∈ U, (P i)^d).natTrailingDegree = d * ∑ i ∈ U, (P i).natTrailingDegree := by
  classical
  have e (i : I) (a : ℕ) : ((P i)^a).natTrailingDegree = a * (P i).natTrailingDegree := by
    induction a with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,natTrailingDegree_mul (pow_ne_zero _ (h i)) (h i),ih,Nat.succ_mul]
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi,natTrailingDegree_mul (pow_ne_zero _ (h i))
      (prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero _ (h j))),e,ih,Nat.mul_add]

theorem adj_defect [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q)
    (l : Matrix (Fin m) (Fin q) K) :
    finrank K (ker (Adj s l).mulVecLin) ≤ catalan s *
      ∑ A : Sub (Fin m) q, (q - (rows l A.val).rank) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨H,hH⟩ := transverse l
  let L : Matrix (Fin m) (Fin q) K[X] := Matrix.of fun i j ↦ C (l i j) + X * C (H i j)
  let p (A : Sub (Fin m) q) := (subsetRows A L).det
  have hn (A) : p A ≠ 0 := (hH A).1
  have ht (A) : (p A).natTrailingDegree = q - (rows l A.val).rank :=
    Nat.eq_sub_of_add_eq (hH A).2
  obtain ⟨u,hu⟩ := factorAt hq hm L
  have hc := C_ne_zero.mpr u.ne_zero
  have hp : (∏ A, (p A) ^ catalan s) ≠ 0 :=
    prod_ne_zero_iff.mpr fun A _ ↦ pow_ne_zero _ (hn A)
  have hd : (squareAdj hq hm L).det ≠ 0 := hu.symm ▸ mul_ne_zero hc hp
  have he := originBound _ hd
  have h0 : L.map (evalRingHom 0) = l := by ext; simp [L]
  rw [mapAdj,h0,nullityEnum,hu,natTrailingDegree_mul hc hp,natTrailingDegree_C,
    zero_add,orderProduct univ p hn] at he
  simp_rw [ht] at he
  exact he

end PermExit1.F3
