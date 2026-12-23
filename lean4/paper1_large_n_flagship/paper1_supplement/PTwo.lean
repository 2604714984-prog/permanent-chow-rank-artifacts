import PConclusions
import PBoard

/-! Order two. The permanent requires two products. The two matching
monomials form a minimal first-derivative cover whose diagonal images vanish. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_Chi.Kernel Paper1Check MvPolynomial Finset Module

set_option maxHeartbeats 1400000
universe u v
variable {K : Type u} [Field K] {ι : Type v} [Fintype ι] {n : ℕ}

theorem perm_first_finrank (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    finrank K (D1 (perm K n)) = n^2 := by
  change finrank K (D1 (target K n).val) = _
  rw [first_eq]
  change finrank K (LinearMap.range (Board.polar K n 1)) = _
  rw [(Board.coords K n 1).finrank_eq,finrank_pi,Board.card_at,Cbin,Nat.choose_one_right]

/-- The mn products obtained by dropping one slot span all first derivatives. -/
theorem first_cover_lower [CharZero K] (L : ι → Parent K n) (hn : 0 < n)
    (h : D1 (perm K n) ≤ ⨆ i, D1 (prodForm (L i))) : n ≤ Fintype.card ι := by
  let words : ι × Fin n → Poly K n := fun p => (subprod (L p.1) (univ.erase p.2)).val
  let U := Submodule.span K (Set.range words)
  have inc : (⨆ i, D1 (prodForm (L i))) ≤ U := by
    apply iSup_le
    intro i
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    change pderiv g (subprod (L i) univ).val ∈ U
    rw [subprod_derivative]
    exact U.sum_mem fun t _ => U.smul_mem _
      (Submodule.subset_span (Set.mem_range_self (f := words) (i,t)))
  let : Module.Finite K U := Module.Finite.span_of_finite K (Set.finite_range words)
  have hd := (Submodule.finrank_mono (h.trans inc)).trans (finrank_range_le_card (R := K) words)
  rw [perm_first_finrank,pow_two,Fintype.card_prod,Fintype.card_fin] at hd
  exact Nat.le_of_mul_le_mul_right hd hn

theorem sum_first_cover (L : ι → Parent K n) (h : ∑ i, prodForm (L i) = perm K n) :
    D1 (perm K n) ≤ ⨆ i, D1 (prodForm (L i)) := by
  rw [← h]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  change pderiv g (∑ i, prodForm (L i)) ∈ _
  rw [map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    (Submodule.subset_span ⟨g,rfl⟩)

theorem ordinary_rank_two (K : Type u) [Field K] [CharZero K] :
    IsLeast {m | SumOfProducts K 2 m} 2 := by
  refine ⟨upper_all K (n := 2) le_rfl,?_⟩
  rintro m ⟨L,h⟩
  exact (first_cover_lower L (by decide) (sum_first_cover L h)).trans_eq (Fintype.card_fin m)

namespace Matching

def rows (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) : Parent K n :=
  fun a g => if g = (a,σ a) then 1 else 0

theorem factor (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) (a : Fin n) :
    (linear K n (rows K σ a)).val = X (a,σ a) := by
  simp [linear_apply,rows,ite_smul]

theorem product (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) :
    prodForm (rows K σ) = ∏ a, X (a,σ a) :=
  prod_congr rfl fun a _ => factor K σ a

theorem action (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    X (a,b) * pderiv (a,b) (term (rows K σ)).val =
      if b = σ a then (term (rows K σ)).val else 0 := by
  change X (a,b) * pderiv (a,b) (subprod (rows K σ) univ).val = _
  rw [subprod_derivative,sum_eq_single_of_mem a (mem_univ _)]
  · by_cases e : b = σ a
    · subst b
      rw [ite_eq_left rfl,show rows K σ a (a,σ a) = 1 from ite_eq_left rfl,one_smul,
        ← factor K σ a]
      exact mul_prod_erase _ (fun t => (linear K n (rows K σ t)).val) (mem_univ a)
    · simp [rows,e]
  · intro t _ ne
    simp [rows,Ne.symm ne]

theorem vanishing (K : Type u) [Field K] (σ : Equiv.Perm (Fin n)) :
    Y (term (rows K σ)).val = ⊥ := by
  apply bot_unique
  rintro _ ⟨p,rfl⟩
  have hp : ∑ i, p.1.val i = 0 := LinearMap.mem_ker.mp p.1.property
  have hq : ∑ i, p.2.val i = 0 := LinearMap.mem_ker.mp p.2.property
  change diagonal (term (rows K σ)).val p = 0
  simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_prod_type,
    action,smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [← sum_smul,sum_add_distrib,hp,Equiv.sum_comp σ p.2.val,hq,add_zero,zero_smul]

theorem zero_delta (K : Type u) [Field K] (n : ℕ) :
    delta (rows K (n := n)) = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply LinearMap.ker_eq_bot.mpr
  intro x y _
  funext σ
  apply Subtype.ext
  have zero (p : ↥(family Y (rows K) σ)) : p.val = 0 := by
    have h : p.val ∈ Y (term (rows K σ)).val := p.property
    rw [vanishing] at h
    exact h
  exact (zero (x σ)).trans (zero (y σ)).symm

theorem two (K : Type u) [Field K] :
    let L := rows K (n := 2)
    Fintype.card (Equiv.Perm (Fin 2)) = 2 ∧
    (∑ σ, prodForm (L σ)) = perm K 2 ∧
    D1 (perm K 2) ≤ ⨆ σ, D1 (prodForm (L σ)) ∧
    (∀ σ, Y (prodForm (L σ)) = ⊥) ∧ delta L = 0 := by
  intro L
  have h : (∑ σ, prodForm (L σ)) = perm K 2 := sum_congr rfl fun σ _ => product K σ
  exact ⟨by rw [Fintype.card_perm,Fintype.card_fin]; rfl,h,sum_first_cover L h,
    vanishing K,zero_delta K 2⟩

end Matching
end Paper1
