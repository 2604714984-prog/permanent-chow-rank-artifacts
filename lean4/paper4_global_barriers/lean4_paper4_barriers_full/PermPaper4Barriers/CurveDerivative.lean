module

public import PermPaper4Barriers.CurveBatch
public import PermPaper4Barriers.SmithPhysical
public import Mathlib.RingTheory.LaurentSeries

open Finset MvPolynomial Module
noncomputable section
namespace PermPaper4Barriers.CurveA
open Curve
@[expose] public section

/-- The actual space of order n-j coordinate derivatives, allowing repeats. -/
def derivatives {n : ℕ} {F : Type} [Field F] (j : ℕ) (p : MvPolynomial (Fin n × Fin n) F) :=
  Submodule.span F {f | ∃ xs : List (Smith.Cell n), xs.length = n-j ∧ f = Smith.partials p xs}

variable {n j : ℕ} {F : Type} [Field F]

/-- One linear form in each column. -/
def lin (a : Fin n → Fin n → F) (c : Fin n) : MvPolynomial (Fin n × Fin n) F :=
  ∑ i, C (a c i) * X (i,c)

theorem deriv_lin (a : Fin n → Fin n → F) (i c d : Fin n) :
    pderiv (i,c) (lin a d) = if c = d then C (a c i) else 0 := by
  simp only [lin, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, Prod.mk.injEq]
  by_cases h : c = d
  · subst d
    rw [sum_eq_single i]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  · simp [h, Ne.symm h]

theorem deriv_prod (a : Fin n → Fin n → F) (i c : Fin n) (J : Finset (Fin n)) :
    pderiv (i,c) (∏ d ∈ J, lin a d) =
      if c ∈ J then C (a c i) * ∏ d ∈ J.erase c, lin a d else 0 := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert d J hd ih =>
    rw [prod_insert hd, pderiv_mul, deriv_lin, ih]
    by_cases h : c = d
    · subst d
      simp [hd]
    · rw [erase_insert_of_ne (Ne.symm h)]
      by_cases hj : c ∈ J
      · simp [h, hj, prod_insert (show d ∉ J.erase c by simp [hd]), mul_left_comm]
      · simp [h,hj]

theorem partials_subproduct (a : Fin n → Fin n → F) (xs : List (Smith.Cell n)) :
    Smith.partials (∏ d, lin a d) xs = 0 ∨
    ∃ (J : Finset (Fin n)) (r : F), J.card + xs.length = n ∧
      Smith.partials (∏ d, lin a d) xs = r • ∏ d ∈ J, lin a d := by
  induction xs with
  | nil => exact Or.inr ⟨univ,1,by simp,by simp [Smith.partials]⟩
  | cons x xs ih =>
    obtain ⟨i,c⟩ := x
    rw [Smith.partials_cons]
    rcases ih with he|⟨J,r,hJ,he⟩
    · exact Or.inl (by rw [he,map_zero])
    rw [he, MvPolynomial.smul_eq_C_mul, pderiv_C_mul, deriv_prod]
    split_ifs with hc
    · refine Or.inr ⟨J.erase c, r * a c i, ?_, ?_⟩
      · have := card_pos.mpr ⟨c,hc⟩
        rw [card_erase_of_mem hc,List.length_cons]
        omega
      · rw [MvPolynomial.smul_eq_C_mul, map_mul, mul_assoc]
    · exact Or.inl (mul_zero _)

theorem subproduct_partial (a : Fin n → Fin n → F) (i : Fin n) (ha : ∀ c, a c i ≠ 0)
    (m : ℕ) (J : Finset (Fin n)) (hJ : J.card + m = n) :
    ∃ (xs : List (Smith.Cell n)) (r : F), xs.length = m ∧ r ≠ 0 ∧
      Smith.partials (∏ d, lin a d) xs = r • ∏ d ∈ J, lin a d := by
  induction m generalizing J with
  | zero =>
    have he : J = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using hJ.ge)
    exact ⟨[],1,rfl,one_ne_zero,by simp [Smith.partials, he]⟩
  | succ m ih =>
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
      (show J.card < (univ : Finset (Fin n)).card by simp; omega)
    obtain ⟨xs,r,hxs,hr,he⟩ := ih (insert c J) (by rw [card_insert_of_notMem hc]; omega)
    refine ⟨(i,c)::xs, r * a c i, by simp [hxs], mul_ne_zero hr (ha c), ?_⟩
    rw [Smith.partials_cons, he, MvPolynomial.smul_eq_C_mul, pderiv_C_mul, deriv_prod]
    simp [hc, MvPolynomial.smul_eq_C_mul, mul_assoc]

theorem derivatives_prod (a : Fin n → Fin n → F) (i : Fin n) (ha : ∀ c, a c i ≠ 0)
    (hj : j ≤ n) :
    derivatives j (∏ d, lin a d) =
      Submodule.span F (Set.range fun J : Columns n j => ∏ c ∈ J.val, lin a c) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨xs,hxs,rfl⟩
    rcases partials_subproduct a xs with he|⟨J,r,hJ,he⟩
    · rw [he]
      exact Submodule.zero_mem _
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨J,by omega⟩,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    obtain ⟨xs,r,hxs,hr,he⟩ := subproduct_partial a i ha (n-j) J.val (by rw [J.property]; omega)
    have hmem : Smith.partials (∏ d, lin a d) xs ∈ derivatives j (∏ d, lin a d) :=
      Submodule.subset_span ⟨xs,hxs,rfl⟩
    rw [he] at hmem
    exact (Submodule.smul_mem_iff _ hr).mp hmem

variable (K : Type) [Field K]

def entry (s : Signs n) (_c i : Fin n) : RatFunc K :=
  (curveASign s i : RatFunc K) * RatFunc.X ^ (curveAExp n i)

theorem generic_lin (s : Signs n) (c : Fin n) :
    generic (curveASlot K n s c) = lin (entry K s) c := by
  simp [generic, curveASlot, lin, entry, RatFunc.algebraMap_X]

theorem entry_first (hn : 1 ≤ n) (s : Signs n) (c : Fin n) :
    entry K s c ⟨0,hn⟩ = 1 := by simp [entry, curveASign, curveAExp]

theorem deriv_eq (hn : 1 ≤ n) (hj : j ≤ n) (s : Signs n) :
    derivatives j (generic (curveAParent K n s)) =
      Submodule.span (RatFunc K)
        (Set.range fun J : Columns n j => generic (∏ c ∈ J.val, curveASlot K n s c)) := by
  have hg (J : Finset (Fin n)) :
      generic (∏ c ∈ J, curveASlot K n s c) = ∏ c ∈ J, lin (entry K s) c := by
    unfold generic
    rw [map_prod]
    exact prod_congr rfl (fun c _ => generic_lin K s c)
  simp only [curveAParent, hg]
  exact derivatives_prod _ ⟨0,hn⟩ (fun c => by rw [entry_first]; exact one_ne_zero) hj

theorem batch_eq (hn : 1 ≤ n) (hj : j ≤ n) (S : Finset (Signs n)) :
    (⨆ s ∈ S, derivatives j (generic (curveAParent K n s))) = space K j S := by
  simp only [deriv_eq K hn hj]
  apply le_antisymm
  · refine iSup_le fun s => iSup_le fun hs => Submodule.span_mono ?_
    rintro _ ⟨J,rfl⟩
    exact ⟨(J,⟨s,hs⟩),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,s⟩,rfl⟩
    apply Submodule.mem_iSup_of_mem s.val
    apply Submodule.mem_iSup_of_mem s.property
    exact Submodule.subset_span ⟨J,rfl⟩

section Rank

def probe (F : Type) [Field F] (i : Fin n) (J : Finset (Fin n)) (p : Fin n × Fin n) : F :=
  if p.1 = i ∧ p.2 ∈ J then 1 else 0

theorem probe_lin (a : Fin n → Fin n → F) (i : Fin n) (J : Finset (Fin n)) (c : Fin n) :
    eval (probe F i J) (lin a c) = if c ∈ J then a c i else 0 := by
  simp only [lin,map_sum,map_mul,eval_C,eval_X,probe]
  rw [sum_eq_single i]
  · by_cases hc : c ∈ J <;> simp [hc]
  · intro k _ hk
    simp [hk]
  · simp

theorem probe_subproduct (a : Fin n → Fin n → F) (i : Fin n) (J T : Columns n j) :
    eval (probe F i J.val) (∏ c ∈ T.val, lin a c) =
      if T = J then ∏ c ∈ J.val, a c i else 0 := by
  rw [map_prod]
  by_cases h : T = J
  · subst T
    rw [ite_eq_left rfl]
    exact prod_congr rfl (fun c hc => (probe_lin a i J.val c).trans (ite_eq_left hc))
  rw [ite_eq_right h]
  have hs : ¬ T.val ⊆ J.val := fun hsub => h (Subtype.ext
    (eq_of_subset_of_card_le hsub (by rw [T.property,J.property])))
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hs
  exact prod_eq_zero hc ((probe_lin _ _ _ _).trans (ite_eq_right hc'))

theorem independent_subproducts (a : Fin n → Fin n → F) (i : Fin n) (ha : ∀ c, a c i ≠ 0)
    (j : ℕ) :
    LinearIndependent F (fun T : Columns n j => ∏ c ∈ T.val, lin a c) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf J
  have he := congrArg (eval (probe F i J.val)) hf
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, probe_subproduct,
    map_zero] at he
  rw [sum_eq_single_of_mem J (mem_univ _)] at he
  · rw [ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_right (prod_ne_zero_iff.mpr fun c _ => ha c)
  intro T _ hT
  simp [hT]

theorem independent_slots (a : Fin n → Fin n → F) (i : Fin n) (ha : ∀ c, a c i ≠ 0) :
    LinearIndependent F (lin a) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf c
  have he := congrArg (eval (probe F i {c})) hf
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C, probe_lin, mem_singleton,
    map_zero] at he
  rw [sum_eq_single_of_mem c (mem_univ _)] at he
  · rw [ite_eq_left rfl] at he
    exact (mul_eq_zero.mp he).resolve_right (ha c)
  intro T _ hT
  simp [hT]

theorem derivative_rank (a : Fin n → Fin n → F) (i : Fin n) (ha : ∀ c, a c i ≠ 0)
    (hj : j ≤ n) :
    finrank F (derivatives j (∏ c, lin a c)) = n.choose j := by
  rw [derivatives_prod a i ha hj, finrank_span_eq_card (independent_subproducts a i ha j),
    card_columns]

theorem generic_independent (hn : 1 ≤ n) (s : Signs n) :
    LinearIndependent (RatFunc K) (fun c => generic (curveASlot K n s c)) := by
  simp only [generic_lin]
  exact independent_slots _ ⟨0,hn⟩ (fun c => by rw [entry_first]; exact one_ne_zero)

theorem generic_dim (hn : 1 ≤ n) (hj : j ≤ n) (s : Signs n) :
    finrank (RatFunc K) (derivatives j (generic (curveAParent K n s))) = n.choose j := by
  have he : generic (curveAParent K n s) = ∏ c, lin (entry K s) c := by
    unfold generic curveAParent
    rw [map_prod]
    exact prod_congr rfl (fun c _ => generic_lin K s c)
  rw [he]
  exact derivative_rank _ ⟨0,hn⟩ (fun c => by rw [entry_first]; exact one_ne_zero) hj

/-- Unscaled collision over K. All derivatives at layer j have the same
coordinate row-0 span, of dimension choose(n,j). -/
theorem collision_dim (hn : 1 ≤ n) (hj : j ≤ n) :
    finrank K (⨆ s : Signs n, derivatives j (evalZeroPoly K n (curveAParent K n s)) :
      Submodule K (MvPolynomial (Fin n × Fin n) K)) = n.choose j := by
  let i : Fin n := ⟨0,hn⟩
  let a : Fin n → Fin n → K := fun _ k => if k = i then 1 else 0
  have h (s : Signs n) : evalZeroPoly K n (curveAParent K n s) = ∏ c, lin a c := by
    rw [curveA_specializes_to_row0_prod K hn]
    refine prod_congr rfl ?_
    intro c _
    unfold lin
    rw [sum_eq_single i]
    · simp [a,i]
    · intro k _ hk
      simp [a,hk]
    · simp
  have hf : (fun s : Signs n => derivatives j (evalZeroPoly K n (curveAParent K n s))) =
      fun _ => derivatives j (∏ c, lin a c) := funext (fun s => congrArg (derivatives j) (h s))
  rw [hf, iSup_const]
  exact derivative_rank a i (fun _ => by simp [a]) hj

theorem curveA_dimensions (hn : 3 ≤ n) (s : Signs n) :
    LinearIndependent (RatFunc K) (fun c => generic (curveASlot K n s c)) ∧
    finrank (RatFunc K) (derivatives 2 (generic (curveAParent K n s))) = n.choose 2 ∧
    finrank K (⨆ u : Signs n, derivatives 1 (evalZeroPoly K n (curveAParent K n u)) :
      Submodule K (MvPolynomial (Fin n × Fin n) K)) = n ∧
    n < n^2 := by
  refine ⟨generic_independent K (by omega) s, generic_dim K (by omega) (by omega) s, ?_, ?_⟩
  · rw [collision_dim K (by omega) (by omega),Nat.choose_one_right]
  · nlinarith

end Rank

section CurveB

theorem deriv_eq_B (hn : 1 ≤ n) (hj : j ≤ n) (a : Masks n) :
    derivatives j (generic (curveBParent K n ((masks n).symm a))) = parentSpace K a j := by
  have h (c : Fin n) : slot K a c = lin (coeffB K a) c := slot_formula K a c
  rw [generic, ← parent K a]
  simp only [parentSpace, subproduct, h]
  exact derivatives_prod _ ⟨0,hn⟩ (fun c => row_zero_nonzero K a c hn) hj

theorem batch_eq_B (hn : 1 ≤ n) (hj : j ≤ n) :
    (⨆ a : Masks n, derivatives j (generic (curveBParent K n ((masks n).symm a)))) =
      layer K n j := by
  simp only [deriv_eq_B K hn hj, parentSpace]
  apply le_antisymm
  · refine iSup_le fun a => Submodule.span_mono ?_
    rintro _ ⟨J,rfl⟩
    exact ⟨(J,a),rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,a⟩,rfl⟩
    apply Submodule.mem_iSup_of_mem a
    exact Submodule.subset_span ⟨J,rfl⟩

theorem saturated_derivatives_B [CharZero K] (hn : 4 ≤ n) (hj : j = halfR n ∨ j = halfH n) :
    finrank K (special (⨆ a : Masks n, derivatives j
      (generic (curveBParent K n ((masks n).symm a))))) = glynnG n * centralD n := by
  rw [batch_eq_B K (by omega) (by unfold halfR halfH at *; omega)]
  exact flat_rank K hn hj


def physicalDefectB (n : ℕ) : ℤ :=
  let W := fun j a => derivatives j (generic (curveBParent K n ((masks n).symm a)))
  (∑ a : Masks n, (finrank (RatFunc K) (W (halfR n) a) : ℤ)) + (centralD n : ℤ)^2 -
    finrank K (special (⨆ a, W (halfR n) a)) - finrank K (special (⨆ a, W (halfH n) a))

theorem physical_defect_B [CharZero K] (hn : 4 ≤ n) :
    physicalDefectB K n = centralFlatSlack n ∧ physicalDefectB K n < 0 := by
  have he : physicalDefectB K n = flatDefect K n := by
    have hr : halfR n ≤ n := by unfold halfR; omega
    have hh : halfH n ≤ n := by unfold halfH; omega
    unfold physicalDefectB
    dsimp only
    rw [batch_eq_B K (by omega) hr, batch_eq_B K (by omega) hh]
    have ha (a : Masks n) : finrank (RatFunc K)
        (derivatives (halfR n) (generic (curveBParent K n ((masks n).symm a)))) =
        parentH K n (halfR n) a := by
      rw [deriv_eq_B K (by omega) hr]
      rfl
    simp only [ha]
    rfl
  rw [he]
  exact curveB_negative K hn

end CurveB

section Laurent
open scoped RatFunc

/-- Actual extension from the rational-function model to K((t)). -/
def laurent (p : MvPolynomial (Fin n × Fin n) (RatFunc K)) :=
  MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)) p

theorem laurent_slot (s : Signs n) (c : Fin n) :
    laurent K (generic (curveASlot K n s c)) =
    lin (fun c i => algebraMap (RatFunc K) (LaurentSeries K) (entry K s c i)) c := by
  rw [generic_lin]
  simp [laurent,lin]

theorem laurent_identity [CharZero K] (hn : 2 ≤ n) :
    (∑ s : Signs n,
      C (algebraMap (RatFunc K) (LaurentSeries K) (curveAWeight K n s)) *
        laurent K (generic (curveAParent K n s))) = permPoly (LaurentSeries K) n := by
  have h := congrArg (MvPolynomial.map (algebraMap (RatFunc K) (LaurentSeries K)))
    (curveA_generic_identity K hn)
  simpa only [Signs, laurent, generic, permPoly, map_sum, map_mul, map_prod,
    MvPolynomial.map_C, MvPolynomial.map_X] using h

theorem laurent_dimensions (hn : 1 ≤ n) (hj : j ≤ n) (s : Signs n) :
    LinearIndependent (LaurentSeries K) (fun c => laurent K (generic (curveASlot K n s c))) ∧
    finrank (LaurentSeries K) (derivatives j (laurent K (generic (curveAParent K n s)))) =
      n.choose j := by
  let a := fun c i => algebraMap (RatFunc K) (LaurentSeries K) (entry K s c i)
  have ha (c) : a c ⟨0,hn⟩ ≠ 0 := by simp [a,entry_first K hn]
  have hp : laurent K (generic (curveAParent K n s)) = ∏ c, lin a c := by
    unfold laurent generic curveAParent
    rw [map_prod,map_prod]
    exact prod_congr rfl (fun c _ => laurent_slot K s c)
  rw [hp]
  simp only [laurent_slot]
  exact ⟨independent_slots a ⟨0,hn⟩ ha, derivative_rank a ⟨0,hn⟩ ha hj⟩

/-- Theorem 7(1)(a) with both the weighted generic identity and the
unweighted collision over their respective ground fields. -/
theorem curveA_collision [CharZero K] (hn : 3 ≤ n) :
    (∑ s : Signs n, C (algebraMap (RatFunc K) (LaurentSeries K) (curveAWeight K n s)) *
        laurent K (generic (curveAParent K n s))) = permPoly (LaurentSeries K) n ∧
    (∀ s : Signs n,
      LinearIndependent (LaurentSeries K) (fun c => laurent K (generic (curveASlot K n s c))) ∧
      finrank (LaurentSeries K) (derivatives 2 (laurent K (generic (curveAParent K n s)))) =
        n.choose 2 ∧
      evalZeroPoly K n (curveAParent K n s) = ∏ c : Fin n, (X (⟨0,by omega⟩,c))) ∧
    finrank K (⨆ s : Signs n, derivatives 1 (evalZeroPoly K n (curveAParent K n s)) :
      Submodule K (MvPolynomial (Fin n × Fin n) K)) = n ∧ n < n^2 := by
  refine ⟨laurent_identity K (by omega), ?_, ?_, ?_⟩
  · intro s
    obtain ⟨hi,hr⟩ := laurent_dimensions K (n := n) (j := 2) (by omega) (by omega) s
    exact ⟨hi,hr,curveA_specializes_to_row0_prod K (by omega) s⟩
  · rw [collision_dim K (by omega) (by omega),Nat.choose_one_right]
  · nlinarith

end Laurent

/-- Coefficient coordinates of the derivative space are exactly those used
by the true quotient in the Smith section. -/
def readLayer (F : Type) [Field F] (n j : ℕ) :
    MvPolynomial (Smith.Cell n) F →ₗ[F] (Smith.Mono n j → F) where
  toFun f e := f.coeff e.val
  map_add' f g := by funext; simp
  map_smul' c f := by funext; simp

theorem derivatives_in_coordinates (j : ℕ) (p : MvPolynomial (Smith.Cell n) F) :
    Submodule.map (readLayer F n j) (derivatives j p) = Smith.derivativeSpace j p := by
  rw [derivatives, Smith.derivativeSpace, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_,⟨xs,hxs,rfl⟩,rfl⟩
    exact ⟨xs,hxs,rfl⟩
  · rintro ⟨xs,hxs,rfl⟩
    exact ⟨_,⟨xs,hxs,rfl⟩,rfl⟩

end
end PermPaper4Barriers.CurveA

