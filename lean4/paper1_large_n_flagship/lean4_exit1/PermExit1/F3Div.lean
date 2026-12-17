module

public import PermExit1.F3Prime

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset Module LinearMap MvPolynomial
open scoped nonZeroDivisors

section Divisibility
variable {R E I : Type*} [CommRing R] [IsDomain R] [Field E] [Fintype I] [DecidableEq I]

/-- It suffices to lift a matrix after multiplication by a common nonzero denominator. -/
def clears (σ : R →+* E) :=
  ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Matrix J J E),
    ∃ (a : E) (B : Matrix J J R), a ≠ 0 ∧ σ.mapMatrix B = a • V

theorem detPower {J : Type} [Fintype J] [DecidableEq J]
    (M : Matrix J J R) (p : R) (hp : Prime p) (σ : R →+* E)
    (hker : ∀ x, σ x = 0 ↔ p ∣ x) (hc : clears σ) :
    p ^ finrank E (ker (σ.mapMatrix M).mulVecLin) ∣ M.det := by
  let A := σ.mapMatrix M
  obtain ⟨V,U,e,hv,hu,he⟩ := A.exists_rank_normal_form
  obtain ⟨a,B,ha,hB⟩ := hc J V
  have hb : ¬p ∣ B.det := by
    rw [← hker,RingHom.map_det,hB,det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) ((isUnit_iff_isUnit_det _).mp hv).ne_zero
  have hi : V * A = (fromBlocks 1 0 0 0).submatrix e e * U⁻¹ := by
    rw [← he,mul_assoc,mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu),mul_one]
  let d := Fintype.card J - A.rank
  let w (t : Fin A.rank ⊕ Fin d) : R := if t.isRight then p else 1
  have hw (i j : J) : w (e i) ∣ (B*M) i j := by
    by_cases h : (e i).isRight
    · rw [show w (e i) = p from ite_eq_left h,← hker]
      change σ.mapMatrix (B*M) i j = 0
      rw [map_mul,hB,smul_mul_assoc,show σ.mapMatrix M = A from rfl,hi]
      have hg (k : J) : ((fromBlocks 1 0 0 0).submatrix e e :
          Matrix J J E) i k = 0 := by
        rw [submatrix_apply]
        obtain ⟨u,hu⟩ : ∃ u, e i = Sum.inr u := by
          revert h
          cases e i <;> simp
        rw [hu]
        cases e k <;> rfl
      simp only [Matrix.smul_apply,Matrix.mul_apply,hg,zero_mul,sum_const_zero,smul_zero]
    · rw [show w (e i) = 1 from ite_eq_right h]
      exact one_dvd _
  choose D hD using hw
  have eq : B*M = Matrix.of fun i j ↦ w (e i) * Matrix.of D i j := Matrix.ext fun i j ↦ hD i j
  have hd : finrank E (ker (σ.mapMatrix M).mulVecLin) = d := by
    have h := A.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_pi] at h
    change A.rank + finrank E (ker A.mulVecLin) = _ at h
    change finrank E (ker A.mulVecLin) = Fintype.card J - A.rank
    omega
  rw [hd]
  apply hp.pow_dvd_of_dvd_mul_left d hb
  rw [← det_mul,eq,det_mul_column (fun i ↦ w (e i)) (Matrix.of D),
    Equiv.prod_comp,Fintype.prod_sum_type]
  simp [w,d]
end Divisibility


variable {m q s : ℕ} {K : Type*} [Field K]

theorem reduceClears (A : Sub (Fin m) q) [(minorIdeal K A).IsPrime] :
    clears (reduceMinor K A) := by
  intro J _ _ V
  let R := Coeff K m q ⧸ minorIdeal K A
  let F := FractionRing R
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰
    (fun t : J × J ↦ V t.1 t.2)
  have h (i j : J) : ∃ a, reduceMinor K A a = algebraMap R F b.val * V i j := by
    obtain ⟨t,ht⟩ := hb (i,j)
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective t
    refine ⟨a,?_⟩
    rw [← Algebra.smul_def]
    exact ht
  choose B hB using h
  refine ⟨algebraMap R F b.val,Matrix.of B,?_,Matrix.ext hB⟩
  exact (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr
    (nonZeroDivisors.ne_zero b.property)

theorem mapAdj {R E : Type*} [CommRing R] [CommRing E] (σ : R →+* E)
    (l : Matrix (Fin m) (Fin q) R) (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    σ.mapMatrix (squareAdj hq hm l) = squareAdj hq hm (l.map σ) := by
  ext i j
  simp [squareAdj,Adj,RingHom.mapMatrix_apply,map_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro t _
  have he (P : Prop) [Decidable P] (c : ℕ) (u : R) :
      σ (if P then (c:R)*u else 0) = if P then (c:E)*σ u else 0 := by split <;> simp
  exact he _ _ _

theorem nullityEnum (l : Matrix (Fin m) (Fin q) K) (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    finrank K (ker (squareAdj hq hm l).mulVecLin) = finrank K (ker (Adj s l).mulVecLin) := by
  have hr : (squareAdj hq hm l).rank = (Adj s l).rank :=
    Matrix.rank_submatrix (Adj s l) (Equiv.refl _) (adjEnum hq hm)
  have h := (squareAdj hq hm l).mulVecLin.finrank_range_add_finrank_ker
  have g := (Adj s l).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,(adjSize m s q hq hm).1] at h
  rw [finrank_pi] at g
  unfold Matrix.rank at hr
  omega

theorem minorPower [CharZero K] (A : Sub (Fin m) q) (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    minor K A ^ catalan s ∣ (squareAdj hq hm (genericMatrix K m q)).det := by
  let : (minorIdeal K A).IsPrime := primeInZero A hq.1
  have h := adj_mod_kernel K A hq.1 hm
  have hz (x) : reduceMinor K A x = 0 ↔ minor K A ∣ x := by
    rw [reduceMinor,RingHom.comp_apply,map_eq_zero_iff _ (IsFractionRing.injective _ _),
      Ideal.Quotient.eq_zero_iff_mem,minorIdeal,Ideal.mem_span_singleton]
  apply dvd_trans _ (detPower _ _ h.1 _ hz (reduceClears A))
  rw [mapAdj,nullityEnum]
  exact pow_dvd_pow _ h.2

end PermExit1.F3
