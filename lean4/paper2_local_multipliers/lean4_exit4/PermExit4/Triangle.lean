module
public import PermExit4.ChowBarrier

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

abbrev Route (n : ℕ) := Fin n → Fin n
abbrev Scale (K : Type*) [Field K] (n : ℕ) := Fin n → Kˣ

def ratio (a : Scale K n) (r : Route n) : Kˣ := (∏ i, a (r i)) / ∏ i, a i

theorem ratio_perm (a : Scale K n) {r : Route n} (h : Bijective r) : ratio a r = 1 := by
  rw [ratio,h.prod_comp,div_self']

def node (a : Scale K (n+1)) (S : Finset (Fin n)) := ∏ i ∈ S, a i.succ / a 0

/-- Transfer A into slots B, filling unused slots with the first row. -/
theorem upper_route (A B : Finset (Fin n)) (hne : A ≠ B) (hle : A.card ≤ B.card) :
    ∃ r : Route (n+1), ¬Bijective r ∧ ∀ a : Scale K (n+1), ratio a r = node a A / node a B := by
  obtain ⟨D,hd,hc⟩ := exists_subset_card_eq hle
  let e : D ≃ A := Fintype.equivOfCardEq (by simpa using hc)
  let t := fun i : Fin n => if h : i ∈ D then (e ⟨i,h⟩).val.succ else
    if i ∈ B then (0 : Fin (n+1)) else i.succ
  let r : Route (n+1) := Fin.cons (α := fun _ => Fin (n+1)) 0 t
  refine ⟨r,?_,?_⟩
  · obtain ⟨i,hi,hn⟩ := Finset.not_subset.mp (show ¬ B ⊆ A from fun h =>
      hne (eq_of_subset_of_card_le h hle).symm)
    intro h
    obtain ⟨j,hj⟩ := h.surjective i.succ
    cases j using Fin.cases with
    | zero => exact (Fin.succ_ne_zero i) (by simpa [r] using hj.symm)
    | succ j =>
      simp only [r, Fin.cons_succ,t] at hj
      split at hj
      · rename_i h
        exact hn (Fin.succ_injective _ hj ▸ (e ⟨j,h⟩).property)
      · split at hj
        · exact Fin.succ_ne_zero i hj.symm
        · rename_i h
          exact h (Fin.succ_injective _ hj ▸ hi)
  intro a
  let u := fun i : Fin n => a i.succ / a 0
  let g := fun i : Fin n => a (t i) / a 0
  have hg : ∏ i ∈ B, g i = ∏ i ∈ A, u i := by
    rw [← prod_sdiff hd,prod_eq_one (s := B \ D) (f := g) (by
      intro i hi; simp [g,t,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),one_mul]
    rw [D.prod_subtype (p := fun i => i ∈ D) (by simp), A.prod_subtype (p := fun i => i ∈ A) (by simp)]
    exact Fintype.prod_equiv e _ _ (fun i => by simp [g,t,u,i.property])
  have eq : (∏ i, g i) = (∏ i ∈ Bᶜ, u i) * ∏ i ∈ A, u i := by
    rw [← prod_compl_mul_prod B, hg]
    congr 1
    exact prod_congr rfl fun i hi => by
      have hn := mem_compl.mp hi
      simp [g,t,u,hn,show i ∉ D from fun h => hn (hd h)]
  have hr : ratio a r = (∏ i, g i) / ∏ i, u i := by
    simp only [ratio,r,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,g,u,prod_div_distrib]
    rw [mul_div_mul_left_eq_div, div_div_div_cancel_right]
  rw [hr,eq,← prod_compl_mul_prod B u]
  exact mul_div_mul_left_eq_div _ _ _

def triangular (γ : Fin m → K) (a : Fin m → Scale K (n+1)) (A B : Finset (Fin n)) :=
  ∑ i, γ i * (↑(node (a i) A / node (a i) B) : K)

theorem triangular_bound (γ : Fin m → K) (a : Fin m → Scale K (n+1))
    (h : ∀ A B : Finset (Fin n), A.card ≤ B.card → triangular γ a A B = if A = B then 1 else 0) :
    2^n ≤ m := by
  classical
  let v := fun A i => γ i * (node (a i) A : K)
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw A
    by_contra hn
    let s := univ.filter (fun B => w B ≠ 0)
    obtain ⟨B,hB,hmax⟩ := exists_max_image s Finset.card ⟨A,by simp [s,hn]⟩
    have hz : ∑ T, w T * triangular γ a T B = 0 := by
      simp only [triangular,mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      have hi := congrFun hw i
      rw [Finset.sum_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul,Pi.zero_apply,v,← mul_assoc] at hi
      simp only [div_eq_mul_inv, Units.val_mul, ← mul_assoc, ← sum_mul,hi, zero_mul]
    rw [sum_eq_single B] at hz
    · rw [h B B le_rfl,ite_eq_left rfl,mul_one] at hz
      exact (mem_filter.mp hB).2 hz
    · intro T _ ht
      by_cases h0 : w T = 0
      · rw [h0,zero_mul]
      rw [h _ _ (hmax T (by simp [s,h0])),ite_eq_right ht,mul_zero]
    · simp
  simpa [Fintype.card_finset,finrank_pi] using hi.fintype_card_le_finrank

end PermExit4

