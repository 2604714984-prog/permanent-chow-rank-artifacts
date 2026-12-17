module
public import PermPaper4Barriers.SmithMatching

noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace PermPaper4Barriers.Smith
@[expose] public section

variable {n j : ℕ} {K : Type} [CommRing K]

def order (xs : List (Cell n)) : Cell n →₀ ℕ :=
  xs.foldr (fun x d => d + Finsupp.single x 1) 0

theorem order_cons (x : Cell n) (xs : List (Cell n)) :
    order (x :: xs) = order xs + Finsupp.single x 1 := rfl

theorem order_degree (xs : List (Cell n)) : (order xs).degree = xs.length := by
  induction xs with
  | nil => simp [order]
  | cons x xs ih => simp [order_cons,ih]

theorem order_onto (d : Cell n →₀ ℕ) : ∃ xs, order xs = d := by
  induction d using Finsupp.induction₂ with
  | zero => exact ⟨[],rfl⟩
  | add_single i k a _ hk ih =>
    clear hk
    induction k with
    | zero => simpa using ih
    | succ k h =>
      obtain ⟨xs,he⟩ := h
      exact ⟨i :: xs,by rw [order_cons,he,Finsupp.single_add,add_assoc]⟩

def partials (F : MvPolynomial (Cell n) K) (xs : List (Cell n)) : MvPolynomial (Cell n) K :=
  xs.foldr (fun x p => pderiv x p) F

theorem partials_cons (F : MvPolynomial (Cell n) K) (x : Cell n) (xs : List (Cell n)) :
    partials F (x :: xs) = pderiv x (partials F xs) := rfl

/-- Span of the actual iterated partial derivatives of order n-j in degree-j coordinates. -/
def derivativeSpace (j : ℕ) (F : MvPolynomial (Cell n) K) : Submodule K (Mono n j → K) :=
  Submodule.span K {v | ∃ xs : List (Cell n), xs.length = n-j ∧
    v = fun e => (partials F xs).coeff e.val}

def integralPermanent (n : ℕ) (K : Type) [CommRing K] : MvPolynomial (Cell n) K :=
  ∑ p : Equiv.Perm (Fin n), ∏ i, X (i,p i)

theorem full_coeff (K : Type) [CommRing K] (e : Cell n →₀ ℕ) :
    (integralPermanent n K).coeff e = if complete 0 e then 1 else 0 := by
  rw [integralPermanent,coeff_sum]
  simp only [matching_product,coeff_monomial]
  by_cases he : complete 0 e
  · rw [ite_eq_left he]
    obtain ⟨p,hp⟩ := he
    rw [zero_add] at hp
    rw [hp,sum_eq_single_of_mem p (mem_univ _)]
    · simp
    intro q _ hq
    apply ite_eq_right
    intro h
    exact hq (Equiv.ext fun i => (recover_word h).2.1 i (mem_univ _))
  rw [ite_eq_right he]
  apply sum_eq_zero
  intro p _
  apply ite_eq_right
  intro h
  exact he ⟨p,by rw [zero_add,h]⟩

theorem partial_coeff (K : Type) [CommRing K] (xs : List (Cell n)) (e : Cell n →₀ ℕ) :
    (partials (integralPermanent n K) xs).coeff e =
    if complete (order xs) e then 1 else 0 := by
  induction xs generalizing e with
  | nil => exact full_coeff K e
  | cons x xs ih =>
    rw [partials_cons,coeff_pderiv,ih,order_cons]
    have he : complete (order xs) (e + Finsupp.single x 1) =
        complete (order xs + Finsupp.single x 1) e := by
      unfold complete
      rw [add_comm e,add_assoc]
    rw [he]
    split
    · rename_i h
      obtain ⟨p,hp⟩ := h
      have hx : e x = 0 := by
        obtain ⟨i,j⟩ := x
        have h := congrArg (fun a : Cell n →₀ ℕ => a (i,j)) hp
        simp only [Finsupp.add_apply,Finsupp.single_eq_same,word_at] at h
        split at h <;> omega
      simp [hx]
    exact zero_mul _

/-- The complete permanent derivative space is exactly the span of the
disjoint unit-coefficient subpermanents at this degree. -/
theorem integral_space (K : Type) [CommRing K] (n j : ℕ) :
    derivativeSpace j (integralPermanent n K) = (minors n j).space K := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨xs,_,rfl⟩
    by_cases h : ∃ e : Mono n j, complete (order xs) e.val
    · obtain ⟨e,he⟩ := h
      obtain ⟨u,hu⟩ := row_shape _ e he
      apply Submodule.subset_span
      refine ⟨u,?_⟩
      funext a
      simp only [Blocks.indicator,partial_coeff,hu]
    have hz : (fun e : Mono n j => (partials (integralPermanent n K) xs).coeff e.val) = 0 := by
      funext a
      rw [partial_coeff,ite_eq_right (fun ha => h ⟨a,ha⟩)]
      rfl
    rw [hz]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨u,rfl⟩
  apply Submodule.subset_span
  obtain ⟨xs,hx⟩ := order_onto (word (univ \ u.1.val) (matchingPerm u))
  refine ⟨xs,?_,?_⟩
  · rw [← order_degree,hx,word_degree,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin,side_card]
  funext e
  simp only [Blocks.indicator,partial_coeff,hx,complete_iff u _ (match_perm u)]

theorem permanent_row (K : Type) [Field K] (n : ℕ) :
    Band.permanent K n = ∑ p : Equiv.Perm (Fin n), ∏ i, X (i,p i) := by
  unfold Band.permanent
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ ?_
  intro p
  refine Fintype.prod_equiv p _ _ ?_
  intro i
  simp

theorem permanent_space (K : Type) [Field K] (n j : ℕ) :
    derivativeSpace j (Band.permanent K n) = (minors n j).space K := by
  rw [permanent_row]
  exact integral_space _ _ _

end
end PermPaper4Barriers.Smith
