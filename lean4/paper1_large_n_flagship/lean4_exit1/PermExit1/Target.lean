module

public import PermExit1.F0

/-! The apolar quadrics of the physical permanent, tested on all multi-indices. -/
@[expose] public section
noncomputable section
namespace PermExit1

open MvPolynomial Finset
open scoped Classical

variable {K : Type*} [Field K] {n j : ℕ}


/-- Quadratic operators are genuine products of the physical cell symbols. -/
def cellPair (K : Type*) [Field K] (g h : Cell n) : Op K n 2 :=
  ⟨X g * X h, (isHomogeneous_X K g).mul (isHomogeneous_X K h)⟩

def axisSq (K : Type*) [Field K] (n : ℕ) : Set (Op K n 2) :=
  {q | ∃ g h : Cell n, (g.1 = h.1 ∨ g.2 = h.2) ∧ q = cellPair K g h}

def rectDiff (K : Type*) [Field K] (n : ℕ) : Set (Op K n 2) :=
  {q | ∃ i k j l : Fin n, i ≠ k ∧ j ≠ l ∧
    q = cellPair K (i, j) (k, l) - cellPair K (i, l) (k, j)}

namespace Board

def rows (α : Idx n) (i : Fin n) := ∑ j, α (i, j)
def cols (α : Idx n) (j : Fin n) := ∑ i, α (i, j)

def Good (α : Idx n) : Prop := (∀ i, rows α i ≤ 1) ∧ (∀ j, cols α j ≤ 1)

@[simp] theorem rows_add (α β : Idx n) (i : Fin n) :
    rows (α + β) i = rows α i + rows β i := by simp [rows, sum_add_distrib]

@[simp] theorem cols_add (α β : Idx n) (j : Fin n) :
    cols (α + β) j = cols α j + cols β j := by simp [cols, sum_add_distrib]

@[simp] theorem rows_single (i j k : Fin n) :
    rows (Finsupp.single (i, j) 1) k = if i = k then 1 else 0 := by
  simp [rows, Finsupp.single_apply, ite_and]

@[simp] theorem cols_single (i j l : Fin n) :
    cols (Finsupp.single (i, j) 1) l = if j = l then 1 else 0 := by
  by_cases h : j = l <;> simp [cols, Finsupp.single_apply, h]

theorem unique_index (f : Fin n → ℕ) (hf : ∑ i, f i = 1) :
    ∃ a, ∀ i, f i = if a = i then 1 else 0 := by
  let d := Finsupp.equivFunOnFinite.symm f
  have hd : d.sum (fun _ x ↦ x) = 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hf
  obtain ⟨a, ha⟩ := (Finsupp.sum_eq_one_iff d).mp hd
  refine ⟨a, fun i ↦ ?_⟩
  change d i = _
  rw [ha, Finsupp.single_apply]

theorem match_iff (α : Idx n) :
    Match α ↔ (∀ i, rows α i = 1) ∧ (∀ j, cols α j = 1) := by
  have hc (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
      counts (fun i ↦ (i, σ i)) (a, b) = if σ a = b then 1 else 0 := by
    simp [counts, Finsupp.finsetSum_apply, Finsupp.single_apply, ite_and]
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨fun i ↦ by simp [rows, hc], fun j ↦ by simp [cols, hc, ← Equiv.eq_symm_apply]⟩
  · rintro ⟨hr, hc'⟩
    choose f hf using fun i ↦ unique_index (fun j ↦ α (i, j)) (hr i)
    have sur : Function.Surjective f := by
      intro j
      have hn : ∑ i, α (i, j) ≠ 0 := by rw [show ∑ i, α (i, j) = 1 from hc' j]; decide
      obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero hn
      exact ⟨i, by simpa [hf] using hi⟩
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨sur, rfl⟩)
    refine ⟨e, ?_⟩
    ext ⟨i, j⟩
    rw [hc]
    exact hf i j

theorem top_test (α β : Idx n) :
    constantCoeff (act (monomial β 1) (act (monomial α 1) (target K n).val)) =
      if Match (β + α) then (1 : K) else 0 := by
  rw [← act_mul, monomial_mul_monomial, one_mul, act_diag, coeff_target]
  split
  · rename_i h
    have hfac : ∏ g, ((β + α) g).factorial = 1 := by
      apply prod_eq_one
      rintro ⟨i, j⟩ _
      rw [Nat.factorial_eq_one, ← ((match_iff _).mp h).1 i]
      exact single_le_sum (f := fun j ↦ (β + α) (i, j)) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)
    rw [hfac, Nat.cast_one, mul_one]
  · simp

variable [CharZero K]

theorem tests_ext {p q : Poly K n}
    (h : ∀ β : Idx n, constantCoeff (act (monomial β 1) p) =
      constantCoeff (act (monomial β 1) q)) : p = q := by
  apply MvPolynomial.ext
  intro β
  specialize h β
  rw [act_diag, act_diag] at h
  apply mul_left_cancel₀ _ h
  exact_mod_cast prod_ne_zero_iff.mpr (fun g _ ↦ Nat.factorial_ne_zero (β g))

theorem action_eq {α α' : Idx n} (hr : rows α = rows α') (hc : cols α = cols α') :
    act (monomial α 1) (target K n).val = act (monomial α' 1) (target K n).val := by
  apply tests_ext
  intro β
  simp only [top_test, match_iff, rows_add, cols_add, hr, hc]

theorem action_zero {α : Idx n} (h : ¬Good α) :
    act (monomial α 1) (target K n).val = 0 := by
  apply tests_ext
  intro β
  have hm : ¬Match (β + α) := by
    intro hm
    obtain ⟨hr, hc⟩ := (match_iff _).mp hm
    simp only [rows_add, cols_add] at hr hc
    exact h ⟨fun i ↦ (Nat.le_add_left _ _).trans_eq (hr i),
      fun j ↦ (Nat.le_add_left _ _).trans_eq (hc j)⟩
  rw [top_test, ite_eq_right hm, map_zero, map_zero]

end Board

open Board
variable [CharZero K]

theorem axis_ann (g h : Cell n) (hh : g.1 = h.1 ∨ g.2 = h.2) :
    act (cellPair K g h).val (target K n).val = 0 := by
  rcases g with ⟨i, j⟩
  rcases h with ⟨k, l⟩
  change i = k ∨ j = l at hh
  change act (X (i, j) * X (k, l)) _ = _
  rw [X, X, monomial_mul_monomial, one_mul]
  apply action_zero
  intro h
  rcases hh with rfl | rfl
  · simpa using h.1 i
  · simpa using h.2 j

theorem rectangle_ann (i k j l : Fin n) :
    act (cellPair K (i, j) (k, l) - cellPair K (i, l) (k, j)).val (target K n).val = 0 := by
  change act (X (i, j) * X (k, l) - X (i, l) * X (k, j)) _ = _
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  simp only [X, monomial_mul_monomial, one_mul]
  apply action_eq
  · funext t
    simp
  · funext t
    simp [add_comm]

theorem target_ann_mem (K : Type*) [Field K] [CharZero K] (n : ℕ) (n2 : 2 ≤ n) :
    axisSq K n ∪ rectDiff K n ⊆ J_phys K n n2 := by
  intro q hq
  rw [J_phys, IP, SetLike.mem_coe, mem_Ann]
  rcases hq with ⟨g, h, hh, rfl⟩ | ⟨i, k, j, l, _, _, rfl⟩
  · exact axis_ann _ _ hh
  · exact rectangle_ann _ _ _ _

namespace Board

/-- A board carries a pair of equal-sized axis sets. A choice of a matching on it
is harmless: the action depends only on the two sets. -/
abbrev Data (n : ℕ) := {x : Finset (Fin n) × Finset (Fin n) // x.1.card = x.2.card}

abbrev At (n j : ℕ) := Sub (Fin n) j × Sub (Fin n) j

def forget (s : At n j) : Data n :=
  ⟨(s.1.val, s.2.val), s.1.property.trans s.2.property.symm⟩

theorem forget_injective : Function.Injective (forget (n := n) (j := j)) := by
  intro s t h
  exact Prod.ext (Subtype.ext (congrArg (fun x ↦ x.val.1) h))
    (Subtype.ext (congrArg (fun x ↦ x.val.2) h))

def opposite (s : Data n) : Data n :=
  ⟨(s.val.1ᶜ, s.val.2ᶜ), by simp [card_compl, s.property]⟩

def graph (s : Data n) : Idx n :=
  ∑ i : s.val.1, Finsupp.single (i.val, (equivOfCardEq s.property i).val) 1

theorem rows_graph (s : Data n) (i : Fin n) :
    rows (graph s) i = if i ∈ s.val.1 then 1 else 0 := by
  unfold rows graph
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  change (∑ a : s.val.1, rows (Finsupp.single
      (a.val, (equivOfCardEq s.property a).val) 1) i) = _
  simp only [rows_single]
  rw [sum_coe_sort s.val.1 (fun a ↦ if a = i then (1 : ℕ) else 0), sum_ite_eq']

theorem cols_graph (s : Data n) (j : Fin n) :
    cols (graph s) j = if j ∈ s.val.2 then 1 else 0 := by
  unfold cols graph
  simp only [Finsupp.finsetSum_apply]
  rw [sum_comm]
  change (∑ a : s.val.1, cols (Finsupp.single
      (a.val, (equivOfCardEq s.property a).val) 1) j) = _
  simp only [cols_single]
  rw [Equiv.sum_comp (equivOfCardEq s.property) (fun a ↦ if a.val = j then (1 : ℕ) else 0)]
  rw [sum_coe_sort s.val.2 (fun a ↦ if a = j then (1 : ℕ) else 0), sum_ite_eq']

theorem degree_graph (s : Data n) : (graph s).degree = s.val.1.card := by
  simp [graph, Finsupp.degree_single]

theorem graph_pair (s t : Data n) : Match (graph (opposite s) + graph t) ↔ s = t := by
  rw [match_iff]
  simp only [rows_add, cols_add, rows_graph, cols_graph, opposite, mem_compl]
  constructor
  · rintro ⟨hr, hc⟩
    apply Subtype.ext
    apply Prod.ext
    · ext i
      specialize hr i
      split_ifs at hr <;> simp_all
    · ext j
      specialize hc j
      split_ifs at hc <;> simp_all
  · rintro rfl
    constructor <;> intro i <;> split_ifs <;> simp_all

theorem board_of_good (α : Idx n) (hg : Good α) (hj : α.degree = j) :
    ∃ s : At n j, rows α = rows (graph (forget s)) ∧ cols α = cols (graph (forget s)) := by
  let R := univ.filter (fun i ↦ rows α i = 1)
  let C := univ.filter (fun j ↦ cols α j = 1)
  have hr (i : Fin n) : rows α i = if rows α i = 1 then 1 else 0 := by
    have := hg.1 i
    split <;> omega
  have hc (i : Fin n) : cols α i = if cols α i = 1 then 1 else 0 := by
    have := hg.2 i
    split <;> omega
  have hR : R.card = j := by
    rw [← hj, Finsupp.degree_eq_sum, Fintype.sum_prod_type, card_filter]
    exact sum_congr rfl fun i _ ↦ (hr i).symm
  have hC : C.card = j := by
    rw [← hj, Finsupp.degree_eq_sum, Fintype.sum_prod_type, sum_comm, card_filter]
    exact sum_congr rfl fun i _ ↦ (hc i).symm
  refine ⟨(⟨R, hR⟩, ⟨C, hC⟩), ?_, ?_⟩
  · funext i
    simpa only [rows_graph, forget, R, mem_filter, mem_univ, true_and] using hr i
  · funext i
    simpa only [cols_graph, forget, C, mem_filter, mem_univ, true_and] using hc i

end Board

namespace Board

/-- Extract one coordinate by differentiating on a complementary matching. -/
def test (s : Data n) : Poly K n →ₗ[K] K :=
  (lcoeff K 0).comp (act (monomial (graph (opposite s)) 1))

omit [CharZero K] in
theorem test_apply (s : Data n) (α : Idx n) :
    test s (act (monomial α 1) (target K n).val) =
      if Match (graph (opposite s) + α) then (1 : K) else 0 :=
  top_test _ _

omit [CharZero K] in
theorem test_graph (s t : Data n) :
    test s (act (monomial (graph t) 1) (target K n).val) =
      if s = t then (1 : K) else 0 := by
  simp only [test_apply, graph_pair]

/-- A single reconstruction formula applies to the action, and later to the
quotient by the quadrics. Its right hand side uses only the actual polar. -/
theorem reconstruct {M : Type*} [AddCommGroup M] [Module K M]
    {ι : Type*} [Fintype ι] (r : ι → Data n) (hr : Function.Injective r)
    (P : Poly K n →ₗ[K] M) (p : Poly K n)
    (h0 : ∀ α : Idx n, ¬Good α → P (monomial α 1) = 0)
    (he : ∀ α β : Idx n, rows α = rows β → cols α = cols β →
      P (monomial α 1) = P (monomial β 1))
    (hs : ∀ α ∈ p.support, Good α →
      ∃ i, rows α = rows (graph (r i)) ∧ cols α = cols (graph (r i))) :
    P p = ∑ i, test (r i) (act p (target K n).val) • P (monomial (graph (r i)) 1) := by
  let Q : Poly K n →ₗ[K] M := ∑ i, ((test (r i)).comp (act.flip (target K n).val)).smulRight
    (P (monomial (graph (r i)) 1))
  have hf (p : Poly K n) :
      Q p = ∑ i, test (r i) (act p (target K n).val) • P (monomial (graph (r i)) 1) :=
    LinearMap.sum_apply ..
  rw [← hf]
  have hmono (α : Idx n) (ha : α ∈ p.support) : P (monomial α 1) = Q (monomial α 1) := by
    rw [hf]
    by_cases h : Good α
    · obtain ⟨i, h₁, h₂⟩ := hs _ ha h
      rw [he _ _ h₁ h₂, action_eq h₁ h₂]
      simp [test_graph, hr.eq_iff]
    · simp [h0 _ h, action_zero h]
  conv_lhs => rw [← support_sum_monomial_coeff p]
  conv_rhs => rw [← support_sum_monomial_coeff p]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun α ha ↦ ?_
  rw [show monomial α (p.coeff α) = p.coeff α • monomial α 1 by simp [smul_monomial],
    map_smul, map_smul, hmono α ha]

def polar (K : Type*) [Field K] (n j : ℕ) : Op K n j →ₗ[K] Poly K n :=
  (act.flip (target K n).val).domRestrict _

def generator (K : Type*) [Field K] (s : At n j) : LinearMap.range (polar K n j) :=
  ⟨act (monomial (graph (forget s)) 1) (target K n).val,
   ⟨⟨monomial (graph (forget s)) 1, isHomogeneous_monomial _
      ((degree_graph _).trans s.1.property)⟩, rfl⟩⟩

def coords (K : Type*) [Field K] [CharZero K] (n j : ℕ) :
    LinearMap.range (polar K n j) ≃ₗ[K] (At n j → K) where
  toFun p s := test (forget s) p.val
  invFun v := ∑ s, v s • generator K s
  left_inv p := by
    rcases p with ⟨p, ⟨a, rfl⟩⟩
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine (reconstruct forget forget_injective (act.flip (target K n).val) a.val
      (fun _ ↦ action_zero) (fun _ _ ↦ action_eq) ?_).symm
    intro α ha hg
    exact board_of_good α hg (IsHomogeneous.degree_eq_sum_deg_support a.property ha).symm
  right_inv v := by
    funext t
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]
    change (∑ i, v i • test (forget t) (act (monomial (graph (forget i)) 1)
      (target K n).val)) = _
    simp [test_graph, forget_injective.eq_iff]
  map_add' p q := by funext s; simp
  map_smul' c p := by funext s; simp

theorem card_at (n j : ℕ) : Fintype.card (At n j) = (Cbin n j)^2 := by
  simp [At, Sub, Cbin, Fintype.card_finset_len, pow_two]

end Board

theorem board_basis (K : Type*) [Field K] [CharZero K] (n j : ℕ) (hj : j ≤ n) :
    Nonempty (Module.Basis (At n j) K (LinearMap.range (polar K n (n-j)))) ∧
      Module.finrank K (LinearMap.range ((diff hj).flip (target K n))) = (Cbin n j)^2 := by
  constructor
  · have hcard : Fintype.card (At n (n-j)) = Fintype.card (At n j) := by
      simp only [card_at, Cbin, Nat.choose_symm hj]
    exact ⟨(Module.Basis.ofEquivFun (coords K n (n-j))).reindex (Fintype.equivOfCardEq hcard)⟩
  · have hr : Module.finrank K (LinearMap.range (polar K n j)) = (Cbin n j)^2 := by
      rw [(coords K n j).finrank_eq, Module.finrank_pi, card_at]
    have hp : polar K n j =
        (homogeneousSubmodule (Cell n) K (n-j)).subtype.comp ((diff hj).flip (target K n)) := rfl
    rwa [hp, LinearMap.range_comp, Submodule.finrank_map_subtype_eq] at hr

end PermExit1
