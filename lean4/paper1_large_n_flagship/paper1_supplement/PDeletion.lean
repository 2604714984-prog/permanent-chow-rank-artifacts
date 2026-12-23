import PCore
import PBoard
import PermExit1.F4Char
import PermExit1.F4Slice

/-! Section 1. Each word on at most n-2 columns misses a nonfirst row.
The resulting character relation allows a single fixed sign to be removed
from every such subproduct span and from the sum of the actual polar spaces. -/

noncomputable section
namespace Paper1
open PermExit1 MvPolynomial Finset PermExit1.F4_Chi.Char

universe u
variable {n : ℕ}

/-- Product of the columns in A of the normalized sign summand. -/
def columnProduct (K : Type u) [Field K] (s : SigmaN n) (A : Finset (Fin n)) : Poly K n :=
  (subprod (signParent s (1 : Fin n → Kˣ) false) A).val

theorem columnProduct_eq (K : Type u) [Field K] (s : SigmaN n) (A : Finset (Fin n)) :
    columnProduct K s A = ∏ j ∈ A, ∑ a, rowSign K s a • X (a,j) := by
  simp [columnProduct,subprod,linear_apply,Fintype.sum_prod_type,signParent,ite_smul]

private theorem missingRow (A : Finset (Fin n)) (h : A.card + 2 ≤ n) (f : ↥A → Fin n) :
    ∃ i : Fin n, i.val ≠ 0 ∧ ∀ j, f j ≠ i := by
  let z : Fin n := ⟨0,by omega⟩
  let B := insert z (univ.image f)
  have small : B.card < (univ : Finset (Fin n)).card := by
    have h₁ := card_insert_le z (univ.image f)
    have h₂ : (univ.image f).card ≤ A.card :=
      card_image_le.trans (by rw [card_univ,Fintype.card_coe])
    rw [card_univ,Fintype.card_fin]
    unfold B
    omega
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨i,fun he => hi (mem_insert.mpr (Or.inl (Fin.ext he))),fun j he => ?_⟩
  exact hi (mem_insert.mpr (Or.inr (mem_image.mpr ⟨j,mem_univ _,he⟩)))

/-- The character is the unnormalized product of all row signs. -/
theorem deletion_identity (K : Type u) [Field K] [CharZero K]
    (A : Finset (Fin n)) (h : A.card + 2 ≤ n) :
    ∑ s : SigmaN n, chi K univ s • columnProduct K s A = 0 := by
  have exp (s : SigmaN n) : columnProduct K s A =
      ∑ f : ↥A → Fin n, ∏ j : ↥A, rowSign K s (f j) • X (f j,j.val) := by
    rw [columnProduct_eq,← prod_attach]
    exact Fintype.prod_sum _
  simp_rw [exp,smul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun f _ => ?_
  obtain ⟨i,hi,hf⟩ := missingRow A h f
  let v := fun s : SigmaN n => chi K univ s •
    ∏ j : ↥A, rowSign K s (f j) • (X (f j,j.val) : Poly K n)
  have flip (s : SigmaN n) : v (flipRow i s) = - v s := by
    simp [v,flip_chi K univ i hi,rowSign_flip,hi,hf]
  have cancel : ∑ s, v (flipRow i s) = ∑ s, v s :=
    Equiv.sum_comp (flipRow_involutive i).toPerm v
  simp only [flip,sum_neg_distrib] at cancel
  exact neg_eq_self.mp cancel

/-- Removing the same prescribed sign preserves the span on each column set. -/
theorem deletion_span (K : Type u) [Field K] [CharZero K] (s : SigmaN n)
    (A : Finset (Fin n)) (h : A.card + 2 ≤ n) :
    Submodule.span K (Set.range fun t : SigmaN n => columnProduct K t A) =
      Submodule.span K (Set.range fun t : {t : SigmaN n // t ≠ s} =>
        columnProduct K t.val A) := by
  classical
  let W := Submodule.span K (Set.range fun t : {t : SigmaN n // t ≠ s} =>
    columnProduct K t.val A)
  have keep (t : SigmaN n) (ht : t ≠ s) : columnProduct K t A ∈ W :=
    Submodule.subset_span ⟨⟨t,ht⟩,rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨t,rfl⟩
    by_cases ht : t = s
    · subst t
      have hc : chi K univ s ≠ 0 :=
        prod_ne_zero_iff.mpr fun i _ => F4_0.sign_ne K s i
      apply (W.smul_mem_iff hc).mp
      have hs := deletion_identity K A h
      rw [← add_sum_erase _ _ (mem_univ s)] at hs
      rw [eq_neg_of_add_eq_zero_left hs]
      exact W.neg_mem (W.sum_mem fun t he => W.smul_mem _ (keep t (mem_erase.mp he).1))
    · exact keep t ht
  · apply Submodule.span_mono
    rintro _ ⟨t,rfl⟩
    exact ⟨t.val,rfl⟩

/-- Apply one first-row partial in each omitted column. -/
theorem read_columns (K : Type u) [Field K] (s : SigmaN n) (z : Fin n) (hz : z.val = 0)
    (T : Finset (Fin n)) :
    act (∏ j ∈ T, X (z,j)) (signTerm s (1 : Fin n → Kˣ) false).val =
      columnProduct K s Tᶜ := by
  induction T using Finset.induction_on with
  | empty =>
    rw [prod_empty,act_one,compl_empty]
    rfl
  | @insert j T hj ih =>
    rw [prod_insert hj,act_mul,act_X,ih]
    have he : (insert j T)ᶜ = Tᶜ.erase j := by ext; simp
    rw [he,columnProduct,subprod_derivative,sum_eq_single_of_mem j (mem_compl.mpr hj)]
    · simp [signParent,sign_first K s z hz,columnProduct]
    · intro k _ hk
      simp [signParent,hk.symm]

/-- The actual order-p differential image in the original polynomial ring. -/
def signPolars (K : Type u) [Field K] (s : SigmaN n) (p : ℕ) : Submodule K (Poly K n) :=
  LinearMap.range ((act.flip (signTerm s (1 : Fin n → Kˣ) false).val).domRestrict
    (opSpace K n p))

theorem product_mem_polars (K : Type u) [Field K] (hn : 0 < n) (s : SigmaN n)
    (A : Finset (Fin n)) : columnProduct K s A ∈ signPolars K s (n-A.card) := by
  let z : Fin n := ⟨0,hn⟩
  have hh : IsHomogeneous (∏ j ∈ Aᶜ, (X (z,j) : Poly K n)) (n-A.card) := by
    simpa [card_compl] using IsHomogeneous.prod Aᶜ (fun j => X (z,j))
      (fun _ => 1) (fun j _ => isHomogeneous_X K (z,j))
  exact ⟨⟨_,hh⟩,(read_columns K s z rfl Aᶜ).trans
    (congrArg (columnProduct K s) (compl_compl A))⟩

/-- Equality of the sums of the full derivative spaces. Here q is the output degree. -/
theorem deletion_polars (K : Type u) [Field K] [CharZero K] (s : SigmaN n)
    {q : ℕ} (hq : q + 2 ≤ n) :
    (⨆ t : SigmaN n, signPolars K t (n-q)) =
      ⨆ t : {t : SigmaN n // t ≠ s}, signPolars K t.val (n-q) := by
  apply le_antisymm
  · apply iSup_le
    intro t
    rintro _ ⟨a,rfl⟩
    change act a.val (term (signParent t (1 : Fin n → Kˣ) false)).val ∈ _
    rw [F4_W.act_slice _ (by omega)]
    apply Submodule.sum_mem
    intro S _
    apply Submodule.smul_mem
    have size : S.valᶜ.card = q := by rw [card_compl,Fintype.card_fin,S.property]; omega
    have incl : Submodule.span K (Set.range fun u : SigmaN n => columnProduct K u S.valᶜ) ≤
        ⨆ u : {u : SigmaN n // u ≠ s}, signPolars K u.val (n-q) := by
      rw [deletion_span K s _ (by omega)]
      apply Submodule.span_le.mpr
      rintro _ ⟨u,rfl⟩
      apply Submodule.mem_iSup_of_mem u
      simpa only [size] using product_mem_polars K (by omega) u.val S.valᶜ
    exact incl (Submodule.subset_span ⟨t,rfl⟩)
  · exact iSup_le fun t => le_iSup (fun u => signPolars K u (n-q)) t.val

/-- Second-order specialization, stated with actual coordinate partials. -/
theorem deletion_cover (K : Type u) [Field K] [CharZero K] (hn : 2 ≤ n)
    (s : SigmaN n) :
    Cover (fun t : {t : SigmaN n // t ≠ s} => signParent t.val (1 : Fin n → Kˣ) false) := by
  have eq := deletion_polars K s (q := n-2) (by omega)
  rw [Nat.sub_sub_self hn] at eq
  unfold Cover
  simp_rw [second_eq]
  change _ ≤ ⨆ t : {t : SigmaN n // t ≠ s}, signPolars K t.val 2
  rw [← eq]
  rintro _ ⟨a,rfl⟩
  change act a.val (target K n).val ∈ _
  rw [← glynn_sum K n (by omega),map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul]
  exact Submodule.mem_iSup_of_mem t (Submodule.smul_mem _ _ ⟨a,rfl⟩)

theorem upper_by_deletion (K : Type u) [Field K] [CharZero K] : HasCover K 4 7 := by
  classical
  let s : SigmaN 4 := ⟨fun _ => true,fun _ _ => rfl⟩
  have hc : Fintype.card {t : SigmaN 4 // t ≠ s} = 7 := by
    exact (Fintype.card_subtype_compl (fun t : SigmaN 4 => t = s)).trans
      (by rw [Fintype.card_subtype_eq,sigmaCard 4 (by decide)]; rfl)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => signParent (e i).val (1 : Fin 4 → Kˣ) false,?_⟩
  apply (deletion_cover K (by decide) s).trans
  apply iSup_le
  intro t
  obtain ⟨i,rfl⟩ := e.surjective t
  exact le_iSup (fun i => D2 (term (signParent (e i).val (1 : Fin 4 → Kˣ) false)).val) i

end Paper1
