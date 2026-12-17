module

public import PermExit1.F3Shadow

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

def projected (X : Space K n 1) (S : Finset (Fin n)) := X.map (project K S)

def defect (X : Space K n 1) (S : Finset (Fin n)) :=
  S.card - finrank K (projected X S)

theorem project_le (X : Space K n 1) (S : Finset (Fin n)) :
    finrank K (projected X S) ≤ S.card :=
  (Submodule.finrank_le _).trans (by rw [finrank_pi, Fintype.card_coe])

/-- Singleton coordinates indexed by the actual remaining sites. -/
def contract (R : Finset (Fin n)) (X : Space K n 1) :=
  (X ⊓ ker (project K R)).map (project K Rᶜ)

def awayIndex {R S : Finset (Fin n)} (h : Disjoint R S) (i : S) : ↥Rᶜ :=
  ⟨i.val, mem_compl.mpr (disjoint_left.mp h.symm i.property)⟩

theorem unionKer (R S : Finset (Fin n)) :
    ker (project K (R ∪ S)) = ker (project K R) ⊓ ker (project K S) := by
  ext x
  simp only [Submodule.mem_inf, mem_ker, project, select, coe_mk, AddHom.coe_mk,
    funext_iff, Function.comp_apply, Pi.zero_apply, Subtype.forall, mem_union]
  grind

theorem jointProjection (X : Space K n 1) (R S : Finset (Fin n)) :
    finrank K (projected (X ⊓ ker (project K R)) S) + finrank K (projected X R) =
      finrank K (projected X (R ∪ S)) := by
  have a := restrict_rank_add (project K (R ∪ S)) X
  have b := restrict_rank_add (project K R) X
  have c := restrict_rank_add (project K S) (X ⊓ ker (project K R))
  rw [unionKer, ← inf_assoc] at a
  rw [rk, range_domRestrict] at a b c
  unfold projected
  omega

theorem contract_rank (R : Finset (Fin n)) (X : Space K n 1) (S : Finset (Fin n))
    (h : Disjoint R S) :
    finrank K ((contract R X).map (select K (awayIndex h))) + finrank K (projected X R) =
      finrank K (projected X (R ∪ S)) := by
  rw [contract, ← Submodule.map_comp]
  exact jointProjection X R S

theorem project_mono (X : Space K n 1) {R S : Finset (Fin n)} (h : R ⊆ S) :
    finrank K (projected X R) ≤ finrank K (projected X S) := by
  have he := jointProjection X R S
  rw [union_eq_right.mpr h] at he
  omega

theorem intersectionBound (X : Space K n 1) (S T : Finset (Fin n)) :
    (T ∩ S).card ≤ finrank K (projected X S) + defect X T := by
  have he := jointProjection X S (T \ S)
  rw [union_sdiff_self_eq_union] at he
  have h1 := project_mono X (subset_union_right (s₁ := S) (s₂ := T))
  have h2 := project_le (X ⊓ ker (project K S)) (T \ S)
  have := card_sdiff_add_card_inter T S
  unfold defect
  omega

theorem incidentTotal (k : ℕ) (S : Finset (Fin n)) :
    n * (∑ T : Sub (Fin n) k, (T.val ∩ S).card) = S.card * n.choose k * k := by
  by_cases hk : k = 0
  · subst k
    simp [show ∀ T : Sub (Fin n) 0, T.val = ∅ from fun T ↦ card_eq_zero.mp T.property]
  by_cases hn : n = 0
  · subst n
    simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
  have h (T : Sub (Fin n) k) :
      (T.val ∩ S).card = ∑ i ∈ S, if i ∈ T.val then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext
    simp [and_comm]
  simp_rw [h]
  rw [sum_comm]
  have e (i : Fin n) : (∑ T : Sub (Fin n) k, if i ∈ T.val then 1 else 0) =
      (n-1).choose (k-1) := by
    have a := countAbove (k := k) {i} (by simp; omega)
    simpa only [singleton_subset_iff, card_filter, card_singleton] using a
  simp_rw [e]
  rw [sum_const, smul_eq_mul, mul_left_comm]
  have p := Nat.add_one_mul_choose_eq (n-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ k)] at p
  rw [p,mul_assoc]

theorem fixedAverage (hn : 0 < n) (X : Space K n 1) (k : ℕ) (hk : k ≤ n)
    (S : Finset (Fin n)) :
    (k : ℚ)*S.card/n ≤ (finrank K (projected X S) : ℚ) +
      (∑ T : Sub (Fin n) k, (defect X T.val : ℚ)) / (n.choose k : ℚ) := by
  have h := sum_le_sum (s := univ) (fun (T : Sub (Fin n) k) _ ↦ intersectionBound X S T.val)
  rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ] at h
  have hc : Fintype.card (Sub (Fin n) k) = n.choose k := by simp [Sub]
  rw [hc] at h
  have h' := Nat.mul_le_mul_left n h
  rw [incidentTotal] at h'
  have hq : (S.card : ℚ) * (n.choose k) * k ≤
      (n : ℚ) * ((n.choose k : ℚ) * finrank K (projected X S) +
      ∑ T : Sub (Fin n) k, (defect X T.val : ℚ)) := by exact_mod_cast h'
  have hp := Nat.choose_pos hk
  field_simp
  linarith

end PermExit1.F3
