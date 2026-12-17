module
public import PermExit4.PhysicalBarrier
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
open Finset Module MvPolynomial Function
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}

/-- Distinct cells force a permutation of the chosen variables in the factor slots. -/
theorem coeff_distinct (s : Slots K (Grid n) n) (w : Fin n → Grid n) (hw : Injective w) :
    (ordinary s).coeff (degreeOf w) =
      ∑ e : Equiv.Perm (Fin n), ∏ i, s i (w (e i)) := by
  classical
  rw [expand_ordinary,coeff_sum]
  simp only [coeff_smul,smul_eq_mul,word_monomial,coeff_monomial,mul_ite,mul_one,mul_zero,
    ← sum_filter]
  symm
  refine sum_bij (fun (e : Equiv.Perm (Fin n)) _ => w ∘ e) ?_ ?_ ?_ ?_
  · intro e _
    exact mem_filter.mpr ⟨mem_univ _,
      e.bijective.sum_comp (fun i => Finsupp.single (w i) (1 : ℕ))⟩
  · intro e _ f _ he
    exact Equiv.ext fun i => hw (congrFun he i)
  · intro v hv
    have he := (mem_filter.mp hv).2
    have hvw (a) : (∃ i, v i = a) ↔ ∃ i, w i = a := by
      rw [← support_degree,← support_degree, he]
    choose f hf using fun i => (hvw (v i)).mp ⟨i,rfl⟩
    have hs : Surjective f := by
      intro i
      obtain ⟨j,hj⟩ := (hvw (w i)).mpr ⟨i,rfl⟩
      exact ⟨j,hw ((hf j).trans hj)⟩
    have hb := (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs,rfl⟩
    exact ⟨Equiv.ofBijective _ hb,mem_univ _,funext hf⟩
  · intro _ _
    rfl

def denseSlots (K : Type*) [Field K] (n : ℕ) : Slots K (Grid n) n :=
  fun a j => (↑(a.val+1) : K) ^ j.2.val

def denseConstant (n : ℕ) : ℕ :=
  ∑ e : Equiv.Perm (Fin n), ∏ i, (i.val+1) ^ (e i).val

theorem dense_constant_pos (n : ℕ) : 0 < denseConstant n :=
  Finset.sum_pos (fun _ _ => Finset.prod_pos (fun _ _ => Nat.pow_pos (Nat.succ_pos _)))
    univ_nonempty

theorem dense_coefficient (q : Index n) (hq : Bijective q.2) :
    coefficients (ordinary (denseSlots K n)) q = (denseConstant n : K) := by
  have hi : Injective (cells q) := fun _ _ h => hq.injective (congrArg Prod.snd h)
  rw [coefficients,coeff_distinct _ _ hi,denseConstant,Nat.cast_sum]
  let p := Equiv.ofBijective _ hq
  refine Fintype.sum_equiv (Equiv.mulLeft p) _ _ ?_
  intro e
  rw [Nat.cast_prod]
  apply prod_congr rfl
  intro i _
  rw [Nat.cast_pow]
  rfl

theorem dense_support [CharZero K] (n : ℕ) :
    supported (coefficients (ordinary (denseSlots K n))) (denseConstant n : K) := by
  have h := Nat.cast_ne_zero (R := K) |>.mpr (dense_constant_pos n).ne'
  refine ⟨h,fun q hq => dense_coefficient q hq.2,fun r => ?_⟩
  rw [dense_coefficient (r,id) bijective_id]
  exact h

/-- The column missed by row scaling yields a constant multiplier. -/
theorem row_only_refutation [CharZero K] (hn : 0 < n) (hm : 0 < m) :
    ∃ L : MvPolynomial (Grid (n+1)) K →ₗ[K] K,
      ∀ y : Fin m → Scale K (n+1),
        L (residual (fun a => normalizedSeed (denseSlots K (n+1)) (denseConstant (n+1)) m (a,1))
          (permanent K (n+1)) y) = 1 := by
  classical
  let q : Index (n+1) := (id,fun _ => 0)
  let c : K := denseConstant (n+1)
  let b : K := (n+1).factorial
  have hq : ¬ matching q := by
    intro h
    have he := h.2.injective (show q.2 (Fin.succ ⟨0,hn⟩) = q.2 0 from rfl)
    exact Fin.succ_ne_zero _ he
  have hc : c ≠ 0 := (dense_support _).1
  have hb : b ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have coeff : coefficients (ordinary (denseSlots K (n+1))) q = b := by
    have hi : Injective (cells q) := fun _ _ h => congrArg Prod.fst h
    rw [coefficients,coeff_distinct _ _ hi]
    simp [denseSlots,cells,q,b,Fintype.card_perm]
  let l := (LinearMap.proj q : Coeff K (n+1) →ₗ[K] K).comp readCoeffs
  have hv (a : Scale K (n+1)) :
      l (normalizedSeed (denseSlots K (n+1)) c m (a,1)) = b/((m : K)*c) := by
    change coefficients (normalizedSeed (denseSlots K (n+1)) c m (a,1)) q = _
    unfold normalizedSeed
    rw [physical_scaling,← scale_normalize,normalize,coeff]
    simp [character,ratio,q]
  have ht : l (permanent K (n+1)) = 0 := by
    change coefficients (permanent K (n+1)) q = 0
    rw [physical_target,target,ite_eq_right hq]
  refine ⟨(c/b) • l,?_⟩
  intro y
  change (c/b) * l (∑ i, normalizedSeed (denseSlots K (n+1)) c m (y i,1) - permanent K (n+1)) = 1
  simp only [map_sub,map_sum,hv,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_zero]
  field_simp

theorem dense_independent [CharZero K] (hn : 0 < n) :
    LinearIndependent K (denseSlots K n) ∧ ∀ i j, denseSlots K n i j ≠ 0 := by
  refine ⟨?_,fun i j => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val))⟩
  rw [Fintype.linearIndependent_iff]
  intro v hv i
  let f := fun j : Fin n => (↑(j.val+1) : K)
  have hf : Injective f := fun _ _ h => Fin.ext (Nat.succ.inj (Nat.cast_injective h))
  have hw : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro k
    simpa [sum_apply,denseSlots,f] using congrFun hv (⟨0,hn⟩,k)
  exact congrFun hw i

/-- A concrete mixed seed realizes the separation at every admissible order. -/
theorem dense_separation [CharZero K] (hm : 0 < m) (ht : m < 2^n)
    {U : Set (Fin m → Torus K (n+1))} (hu : Patch (torusRing K (n+1)) U) :
    let s := denseSlots K (n+1)
    let φ := normalizedSeed s (denseConstant (n+1)) m
    LinearIndependent K s ∧ (∀ i j, s i j ≠ 0) ∧
    Witness K φ (permanent K (n+1)) U ∧ NoIdentity K φ (permanent K (n+1)) U true ∧
    ∀ y : Fin m → Torus K (n+1), ∑ i, φ (y i) ≠ permanent K (n+1) := by
  obtain ⟨hi,he⟩ := dense_independent (K := K) (Nat.succ_pos n)
  obtain ⟨hw,hn,ho,_⟩ := physical_separation _ (dense_support _) hm ht hu
  exact ⟨hi,he,hw,hn,ho⟩

end PermExit4
