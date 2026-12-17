module

public import PermExit1.F3Shadow
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset
variable {n j : ℕ} {K : Type*} [Field K]

def avoidSum (x : Layer K (Fin n) j) (U : Finset (Fin n)) : K :=
  ∑ S, if Disjoint U S.val then x S else 0

theorem avoidLower [CharZero K] (lo : 2*j ≤ n) (x : Layer K (Fin n) j)
    (hz : ∀ A : Sub (Fin n) j, avoidSum x A.val = 0)
    (U : Finset (Fin n)) (hu : U.card ≤ j) : avoidSum x U = 0 := by
  let A := univ.filter (fun T : Sub (Fin n) j ↦ U ⊆ T.val)
  have he : ∑ T ∈ A, avoidSum x T.val = 0 := sum_eq_zero fun t _ ↦ hz t
  unfold avoidSum at he
  rw [sum_comm] at he
  let m := (n-j-U.card).choose (j-U.card)
  have hm : (m:K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  apply (mul_eq_zero.mp (show (m:K)*avoidSum x U = 0 from ?_)).resolve_left hm
  refine Eq.trans ?_ he
  rw [avoidSum,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  by_cases h : Disjoint U S.val
  · rw [ite_eq_left h]
    have e : (A.filter fun T ↦ Disjoint T.val S.val).card = m := by
      have hs := subset_compl_iff_disjoint_right.mpr h
      have hh := card_filter_powersetCard_subset U S.valᶜ j hs hu
      rw [card_compl, Fintype.card_fin,S.property] at hh
      refine Eq.trans ?_ hh
      apply card_bij (fun t _ ↦ t.val)
      · intro t ht
        obtain ⟨g,hg⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_compl_iff_disjoint_right.mpr hg,
          t.property⟩,(mem_filter.mp g).2⟩
      · exact fun _ _ _ _ e ↦ Subtype.ext e
      · intro t ht
        obtain ⟨g,hg⟩ := mem_filter.mp ht
        obtain ⟨l,c⟩ := mem_powersetCard.mp g
        exact ⟨⟨t,c⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hg⟩,
          subset_compl_iff_disjoint_right.mp l⟩,rfl⟩
    rw [e]
  · have e : (A.filter fun T ↦ Disjoint T.val S.val) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      exact h (disjoint_of_subset_left (mem_filter.mp h1).2 h2)
    rw [ite_eq_right h,e,card_empty,Nat.cast_zero,zero_mul,mul_zero]

theorem avoidInvert [CharZero K] (lo : 2*j ≤ n) (x : Layer K (Fin n) j)
    (hz : ∀ A : Sub (Fin n) j, avoidSum x A.val = 0) : x = 0 := by
  have h (U V : Finset (Fin n)) (hs : U.card + V.card ≤ j) :
      (∑ S, if U ⊆ S.val ∧ Disjoint V S.val then x S else 0) = 0 := by
    induction U using Finset.induction_on generalizing V with
    | empty =>
      simpa [avoidSum] using avoidLower lo x hz V (by simpa using hs)
    | @insert i U hi ih =>
      rw [card_insert_of_notMem hi] at hs
      have h1 := ih V (by omega)
      have h2 := ih (insert i V) (by have := card_insert_le i V; omega)
      refine Eq.trans ?_ ((congrArg₂ (· - ·) h1 h2).trans (sub_zero _))
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro S _
      simp only [insert_subset_iff,disjoint_insert_left]
      split_ifs <;> first | exact (sub_zero _).symm | exact (sub_self _).symm | grind
  funext A
  have he := h A.val ∅ (by simp [A.property])
  have e (S : Sub (Fin n) j) : A.val ⊆ S.val ↔ S = A :=
    ⟨fun ha ↦ Subtype.ext (eq_of_subset_of_card_le ha (by rw [A.property,S.property])).symm,
     by rintro rfl; exact Subset.rfl⟩
  simpa [e] using he

def allOnes (K : Type*) [Field K] (n : ℕ) : Sq K (Fin n) :=
  fun S ↦ if S.card = 1 then 1 else 0

def onesPow (K : Type*) [Field K] (n : ℕ) : ℕ → Sq K (Fin n)
  | 0 => unit K ∅
  | d+1 => sqMul (allOnes K n) (onesPow K n d)

theorem onesCoeff (S : Finset (Fin n)) (d : ℕ) :
    onesPow K n d S = if S.card = d then (d.factorial:K) else (0:K) := by
  induction d generalizing S with
  | zero => simp [onesPow,unit]
  | succ d ih =>
    rw [onesPow,sqMul_singleton _ _ (by intro s h; simp [allOnes,h])]
    by_cases h : S.card = d+1
    · rw [ite_eq_left h]
      have e (t : Fin n) (ht : t ∈ S) :
          allOnes K n {t} * onesPow K n d (S.erase t) = (d.factorial:K) := by
        simp [allOnes,ih,card_erase_of_mem ht,h]
      rw [sum_congr rfl e,sum_const,nsmul_eq_mul,h,Nat.factorial_succ,Nat.cast_mul]
    · rw [ite_eq_right h]
      apply sum_eq_zero
      intro t ht
      rw [ih,ite_eq_right (by have := card_erase_add_one ht; omega),mul_zero]

def timesOnes (K : Type*) [Field K] (n j : ℕ) :
    Layer K (Fin n) j →ₗ[K] Layer K (Fin n) (n-j) :=
  (Bridge.select K Subtype.val).comp ((sqMul.flip (onesPow K n (n-2*j))).comp embedLayer)

theorem onesValue (lo : 2*j ≤ n) (x : Layer K (Fin n) j) (A : Sub (Fin n) j) :
    timesOnes K n j x (complement (by omega : j ≤ n) A) =
    ((n-2*j).factorial:K) * avoidSum x A.val := by
  change sqMul (embedLayer x) (onesPow K n (n-2*j)) A.valᶜ = _
  rw [sqMul_apply, ← sum_filter_of_ne (p := fun S : Finset (Fin n) ↦ S.card = j)
    (by intro S _ hh; by_contra h; simp [embedLayer_ne x S h] at hh)]
  symm
  rw [avoidSum,mul_sum]
  apply Eq.trans (b := ∑ S ∈ univ.filter (fun S : Sub (Fin n) j ↦ Disjoint A.val S.val),
    ((n-2*j).factorial:K) * x S)
  · rw [sum_filter]
    simp [mul_ite]
  apply sum_bij (fun S _ ↦ S.val)
  · intro S h
    exact mem_filter.mpr ⟨mem_powerset.mpr
      (subset_compl_iff_disjoint_left.mpr (mem_filter.mp h).2), S.property⟩
  · exact fun _ _ _ _ h ↦ Subtype.ext h
  · intro S hs
    obtain ⟨g,h⟩ := mem_filter.mp hs
    exact ⟨⟨S,h⟩,mem_filter.mpr ⟨mem_univ _,subset_compl_iff_disjoint_left.mp
      (mem_powerset.mp g)⟩,rfl⟩
  · intro S hs
    rw [embedLayer_sub,onesCoeff,card_sdiff_of_subset
      (subset_compl_iff_disjoint_left.mpr (mem_filter.mp hs).2),
      card_compl,Fintype.card_fin,S.property,A.property,ite_eq_left (by omega),mul_comm]

def addOnes (R : Type*) [CommRing R] (n j : ℕ) :
    Matrix (Sub (Fin n) j) (Sub (Fin n) j) R :=
  Matrix.of fun A S ↦ if Disjoint A.val S.val then ((n-2*j).factorial:R) else 0

theorem complementInjective (K : Type*) [Field K] [CharZero K] (lo : 2*j ≤ n) :
    (addOnes ℤ n j).det ≠ 0 ∧ Function.Bijective (timesOnes K n j) := by
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
    apply hx
    let y : Layer ℚ (Fin n) j := fun S ↦ (x S:ℚ)
    have hy : y = 0 := by
      apply avoidInvert lo
      intro A
      have hh := congrFun he A
      change (∑ S, (if Disjoint A.val S.val then ((n-2*j).factorial:ℤ) else 0) * x S) = 0 at hh
      have hz : ((n-2*j).factorial:ℤ) * (∑ S, if Disjoint A.val S.val then x S else 0) = 0 := by
        simpa only [mul_sum,ite_mul,mul_ite,mul_zero,zero_mul] using hh
      have ht := (mul_eq_zero.mp hz).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      unfold avoidSum y
      simpa using congrArg (Int.cast : ℤ → ℚ) ht
    funext S
    have hq : (x S:ℚ) = 0 := congrFun hy S
    exact_mod_cast hq
  · have hi : Function.Injective (timesOnes K n j) := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      apply avoidInvert lo
      intro A
      have e := onesValue lo x A
      rw [hx,Pi.zero_apply] at e
      exact (mul_eq_zero.mp e.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    refine ⟨hi,(injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
    rw [layer_finrank,layer_finrank,Nat.choose_symm (by omega : j ≤ n)]

end PermExit1.F3
