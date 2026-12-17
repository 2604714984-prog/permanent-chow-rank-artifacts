module

public import PermExit1.F3Adj

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

open MvPolynomial

def FullAt (L : Parent K n) (n2 : 2 ≤ n) : Prop :=
  LinearIndependent K L ∧ J_i L n2 = ⊤

variable {ι : Type*}

def FirstEq (L : ι → Parent K n) (n2 : 2 ≤ n) (D : Finset ι)
    (j : ℕ) (hj : j+2 ≤ n) : Prop := by
  classical
  exact ∀ (τ : Fin D.card ≃ ↥D) (t : Fin D.card),
    let E := (univ.filter fun a ↦ a < t).image (fun a ↦ (τ a).val)
    Cbin n j * finrank K (Nij (ordinary L n2) E (τ t).val (j+2) hj) =
      Cbin n (j+2) * finrank K (Vij (ordinary L n2) E (τ t).val j (by omega))

/-- Repetitions are allowed in the ordinary symmetric power. -/
def SymPow (L : Parent K n) (d : ℕ) :=
  Submodule.span K (Set.range (fun t : Fin d → Fin n ↦
    ∏ i, (linear K n (L (t i))).val))

def onSlots (L : Parent K n) : Op K n 1 →ₗ[K] (Fin n → K) :=
  LinearMap.pi fun i ↦ ((lcoeff K 0).comp (act.flip (linear K n (L i)).val)).domRestrict _

theorem firstRule (f : Op K n 1) (p q : Poly K n) :
    act f.val (p*q) = act f.val p * q + p * act f.val q := by
  obtain ⟨a,rfl⟩ := firstSymbol_surj f
  rw [← cellOp_sum]
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp,map_sum,map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, act_X, Derivation.leibniz, smul_eq_mul,
    sum_mul, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [smul_add, mul_comm q, add_comm, mul_smul_comm, smul_mul_assoc]

theorem slotZero (L : Parent K n) (f : Op K n 1) (h : f ∈ ker (onSlots L)) (i : Fin n) :
    act f.val (linear K n (L i)).val = 0 := by
  have he : constantCoeff (act f.val (linear K n (L i)).val) = 0 :=
    congrFun (mem_ker.mp h) i
  obtain ⟨a,rfl⟩ := firstSymbol_surj f
  rw [← cellOp_sum] at he ⊢
  simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,act_X,pderiv_linear] at he ⊢
  simpa [MvPolynomial.smul_eq_C_mul] using congrArg (C (σ := Cell n)) he

theorem symFirstBound (L : Parent K n) (p : Hom K n j) (hp : p.val ∈ SymPow L j) :
    rk (Board.first p) ≤ n := by
  have hker : ker (onSlots L) ≤ ker (Board.first p) := by
    intro f hf
    change act f.val p.val = 0
    generalize p.val = z at hp ⊢
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t,rfl⟩ := hx
      dsimp only
      generalize (univ : Finset (Fin j)) = s
      induction s using Finset.induction_on with
      | empty =>
        simp only [prod_empty]
        have h := firstRule f 1 1
        simp at h
        exact h
      | insert a s ha ih => rw [prod_insert ha, firstRule, slotZero _ _ hf, ih, zero_mul, mul_zero, add_zero]
    | zero => exact map_zero _
    | add _ _ _ _ h g => rw [map_add,h,g,add_zero]
    | smul c x _ h => rw [map_smul,h,smul_zero]
  have h := Submodule.finrank_mono hker
  have h1 := (onSlots L).finrank_range_add_finrank_ker
  have h2 := (Board.first p).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (range (onSlots L))
  rw [finrank_pi,Fintype.card_fin] at h3
  unfold rk
  omega

abbrev Tuple (_L : ι → Parent K n) (d : ℕ) := ι → Hom K n d

def quadBasis (K : Type*) [Field K] (n : ℕ) (n2 : 2 ≤ n) :
    Basis (Fin (finrank K (J_phys K n n2))) K (J_phys K n n2) := by
  let : Free K (J_phys K n n2) := Free.of_basis (Basis.ofVectorSpace K ↥(J_phys K n n2))
  exact finBasis K _

def jointMap (L : ι → Parent K n) (d : ℕ) (n2 : 2 ≤ n) :
    Tuple L d →ₗ[K] (Fin (finrank K (J_phys K n n2)) → ι → Poly K n) :=
  LinearMap.pi fun a ↦ LinearMap.pi fun i ↦
    ((act ((quadBasis K n n2 a).val.val)).comp
      (homogeneousSubmodule (Cell n) K d).subtype).comp (LinearMap.proj i)

theorem jointInjective [CharZero K] (L : ι → Parent K n) (n2 : 2 ≤ n)
    (d : ℕ) (hd : d≤n ∧ n<d^2) (V : Submodule K (Tuple L d))
    (hV : ∀ y ∈ V, ∀ i, (y i).val ∈ SymPow (L i) d) :
    Function.Injective ((jointMap L d n2).domRestrict V) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  funext i
  change x.val i = 0
  by_contra hn
  have hk (Q : Op K n 2) (hq : Q ∈ J_phys K n n2) :
      act Q.val (x.val i).val = 0 := by
    let f := ((act.flip (x.val i).val).domRestrict (opSpace K n 2)).domRestrict (J_phys K n n2)
    have he : f = 0 := (quadBasis K n n2).ext fun a ↦
      congrFun (congrFun hx a) i
    exact LinearMap.congr_fun he ⟨Q,hq⟩
  exact hd.2.not_ge ((board_rank n2 hd.1 _ hn hk).trans
    (symFirstBound _ _ (hV _ x.property i)))

end PermExit1.F3
