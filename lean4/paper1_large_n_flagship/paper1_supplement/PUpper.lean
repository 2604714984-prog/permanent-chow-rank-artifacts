import PCore
import PermExit1.Target

/-! Deleting any one Glynn sign preserves a second-derivative cover.
For a requested pair of cells, change the second cell to the first row
of that pair. The correction vanishes on the permanent and cancels the
deleted product. The other summands remain actual second derivatives. -/

noncomputable section
namespace Paper1
open PermExit1 MvPolynomial Finset

universe u

private theorem changeRow (K : Type u) [Field K] {n : ℕ} (s : SigmaN n)
    (b : Cell n) (r : Fin n) :
    pderiv b (signTerm s (1 : Fin n → Kˣ) false).val =
      (rowSign K s b.1 * rowSign K s r) •
        pderiv (r,b.2) (signTerm s (1 : Fin n → Kˣ) false).val := by
  let L := signParent s (1 : Fin n → Kˣ) false
  change pderiv b (subprod L univ).val =
    (rowSign K s b.1 * rowSign K s r) • pderiv (r,b.2) (subprod L univ).val
  rw [subprod_derivative, subprod_derivative, smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [smul_smul]
  by_cases h : b.2 = t <;> simp [L,signParent,h,mul_assoc,rowSign_sq]

/-- The omitted sign is arbitrary and fixed for the entire target space. -/
theorem glynn_delete (K : Type u) [Field K] [CharZero K] {n : ℕ}
    (hn : 2 ≤ n) (s : SigmaN n) :
    Cover (fun t : {t : SigmaN n // t ≠ s} => signParent t.val (1 : Fin n → Kˣ) false) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,rfl⟩
  let b' : Cell n := (a.1,b.2)
  let c := rowSign K s b.1 * rowSign K s a.1
  let Q : Poly K n →ₗ[K] Poly K n :=
    (pderiv a).toLinearMap.comp (pderiv b).toLinearMap -
      c • (pderiv a).toLinearMap.comp (pderiv b').toLinearMap
  have hQ (F : Poly K n) :
      Q F = pderiv a (pderiv b F) - c • pderiv a (pderiv b' F) := rfl
  have hz : pderiv a (pderiv b' (target K n).val) = 0 := by
    simpa only [cellPair,act_mul,act_X] using axis_ann (K := K) a b' (Or.inl rfl)
  have htarget : Q (target K n).val = pderiv a (pderiv b (target K n).val) := by
    rw [hQ,hz,smul_zero,sub_zero]
  have hskip : Q (signTerm s (1 : Fin n → Kˣ) false).val = 0 := by
    rw [hQ,changeRow K s b a.1,sub_eq_zero]
    exact (pderiv (R := K) a).toLinearMap.map_smul _ _
  change pderiv a (pderiv b (target K n).val) ∈
    ⨆ t : {t : SigmaN n // t ≠ s}, D2 (signTerm t.val (1 : Fin n → Kˣ) false).val
  rw [← htarget,← glynn_sum K n (by omega),map_sum]
  apply Submodule.sum_mem
  intro t _
  rw [map_smul]
  apply Submodule.smul_mem
  by_cases h : t = s
  · subst t
    rw [hskip]
    exact Submodule.zero_mem _
  · apply Submodule.mem_iSup_of_mem ⟨t,h⟩
    rw [hQ]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨(a,b),rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(a,b'),rfl⟩))

theorem glynn_upper_cover (K : Type u) [Field K] [CharZero K] {n : ℕ} (hn : 2 ≤ n) :
    HasCover K n (G n - 1) := by
  classical
  let s : SigmaN n := ⟨fun _ => true,fun _ _ => rfl⟩
  have hc : Fintype.card {t : SigmaN n // t ≠ s} = G n - 1 := by
    exact (Fintype.card_subtype_compl (fun t : SigmaN n => t = s)).trans
      (by rw [Fintype.card_subtype_eq,sigmaCard n (by omega)]; rfl)
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => signParent (e i).val (1 : Fin n → Kˣ) false,?_⟩
  apply (glynn_delete K hn s).trans
  apply iSup_le
  intro t
  obtain ⟨i,rfl⟩ := e.surjective t
  exact le_iSup (fun i => D2 (term (signParent (e i).val (1 : Fin n → Kˣ) false)).val) i

theorem upper (K : Type u) [Field K] [CharZero K] : HasCover K 4 7 :=
  glynn_upper_cover K (n := 4) (by decide)

end Paper1
