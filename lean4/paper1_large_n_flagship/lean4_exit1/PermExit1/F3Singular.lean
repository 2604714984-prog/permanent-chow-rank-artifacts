module

public import PermExit1.F3Generic

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Matrix

variable {K : Type*} [Field K] {m s q : ℕ}

abbrev Within (R : Finset (Fin m)) (k : ℕ) :=
  ↥(univ.filter fun T : Sub (Fin m) k ↦ T.val ⊆ R)

def expandFree (R : Finset (Fin m)) (k : ℕ) :
    (Within R k → K) →ₗ[K] (Sub (Fin m) k → K) :=
  LinearMap.pi fun S ↦ if h : S.val ⊆ R then
    LinearMap.proj (⟨S,mem_filter.mpr ⟨mem_univ _,h⟩⟩ : Within R k) else 0

def weightedDown (R : Finset (Fin m)) (z : Fin m → K) (s : ℕ) :
    (Within R s → K) →ₗ[K] (Within R (s+1) → K) :=
  (Bridge.select K (Subtype.val : Within R (s+1) → _)).comp
    ((Matrix.of (addEntry z)).mulVecLin.comp (expandFree R s))

def auxColumn (R : Finset (Fin m)) (x : Fin q → K) (s : ℕ) :
    (Within R s → K) →ₗ[K] (Col m s q → K) :=
  LinearMap.pi fun t ↦ divided x t.2 • ((LinearMap.proj t.1).comp (expandFree R s))

theorem hasDivided [CharZero K] (x : Fin q → K) (h : x ≠ 0) (s : ℕ) :
    ∃ β : Aux q s, divided x β ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  induction s with
  | zero => exact ⟨⟨0,rfl⟩,by simp [divided,invFact]⟩
  | succ s ih =>
    obtain ⟨β,hβ⟩ := ih
    refine ⟨Sym.cons i β,fun e ↦ ?_⟩
    have hh := divided_cons x i β
    rw [e,mul_zero] at hh
    exact mul_ne_zero hi hβ hh.symm

theorem auxInj [CharZero K] (R : Finset (Fin m)) (x : Fin q → K) (h : x ≠ 0) (s : ℕ) :
    Function.Injective (auxColumn R x s) := by
  obtain ⟨β,hβ⟩ := hasDivided x h (s+1)
  intro u v he
  funext S
  have e := congrFun he (S.val,β)
  change divided x β * expandFree R s u S.val = divided x β * expandFree R s v S.val at e
  simpa only [expandFree,pi_apply,dite_eq_left (mem_filter.mp S.property).2,proj_apply]
    using mul_left_cancel₀ hβ e

theorem weightedKernel [CharZero K] (l : Matrix (Fin m) (Fin q) K)
    (R : Finset (Fin m)) (x : Fin q → K) (hx : ∀ i ∉ R, (l *ᵥ x) i = 0)
    (y : Within R s → K) (hy : y ∈ ker (weightedDown R (l *ᵥ x) s)) :
    auxColumn R x s y ∈ ker (Adj s l).mulVecLin := by
  rw [mem_ker]
  funext t
  obtain ⟨T,β⟩ := t
  have he : ∑ S, addEntry (l *ᵥ x) T S * expandFree R s y S = 0 := by
    by_cases ht : T.val ⊆ R
    · exact congrFun (mem_ker.mp hy) ⟨T,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
    apply sum_eq_zero
    intro S _
    by_cases hs : S.val ⊆ R
    · suffices h : addEntry (l *ᵥ x) T S = 0 by rw [h,zero_mul]
      apply sum_eq_zero
      intro i _
      split
      · rename_i hi
        exact hx i (fun hm ↦ ht (hi.symm ▸ insert_subset hm hs))
      · rfl
    · simp [expandFree,hs]
  change (∑ a, Adj s l (T,β) a * auxColumn R x s y a) = 0
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (show (∑ S, addEntry (l *ᵥ x) T S * expandFree R s y S) *
    divided x β = 0 by rw [he,zero_mul])
  rw [sum_mul]
  apply sum_congr rfl
  intro S _
  rw [mul_right_comm,← pointApply,sum_mul]
  apply sum_congr rfl
  intro α _
  exact (mul_assoc _ _ _).symm

theorem singularKernel [CharZero K] (hm : m = 2*s+q)
    (l : Matrix (Fin m) (Fin q) K) (A : Sub (Fin m) q) (ha : (subsetRows A l).det = 0) :
    catalan s ≤ finrank K (ker (Adj s l).mulVecLin) := by
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  let R := A.valᶜ
  have hz (i : Fin m) (hi : i ∉ R) : (l *ᵥ x) i = 0 := by
    have hh : i ∈ A.val := by simpa [R] using hi
    obtain ⟨j,hj⟩ := (rowEnum A).surjective ⟨i,hh⟩
    have e : (l *ᵥ x) (rowEnum A j).val = 0 := congrFun h j
    rwa [hj] at e
  let g := weightedDown R (l *ᵥ x) s
  let f := ((auxColumn R x s).domRestrict (ker g)).codRestrict (ker (Adj s l).mulVecLin)
    (fun y ↦ weightedKernel l R x hz y.val y.property)
  have hin : Function.Injective f := fun _ _ e ↦
    Subtype.ext (auxInj R x hx s (congrArg Subtype.val e))
  apply le_trans _ (finrank_le_finrank_of_injective hin)
  have ht := g.finrank_range_add_finrank_ker
  have hl := Submodule.finrank_le (range g)
  have hc (k : ℕ) : finrank K (Within R k → K) = (2*s).choose k := by
    unfold Within
    rw [finrank_pi,Fintype.card_coe,countBelow,show R.card = 2*s by
      rw [show R = A.valᶜ from rfl,card_compl,Fintype.card_fin,A.property];omega]
  rw [hc] at ht hl
  have he := Nat.choose_succ_right_eq (2*s) s
  rw [show 2*s-s = s by omega] at he
  have hcat := succ_mul_catalan_eq_centralBinom s
  rw [Nat.centralBinom] at hcat
  have eq : (2*s).choose (s+1) + catalan s = (2*s).choose s := by
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < s+1)
    nlinarith
  omega

end PermExit1.F3
