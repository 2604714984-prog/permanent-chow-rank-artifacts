module
public import PermPaper4Barriers.GradModel

open Finset MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Grad
@[expose] public section

variable {K σ : Type} [Field K] [Fintype σ]

/-- Coordinate multipliers with a joint degree bound for a polynomial difference. -/
def Divided (P : σ → K) (f : MvPolynomial σ K) (d : ℕ) : Prop :=
  ∃ Q : σ → MvPolynomial σ K, (∀ j, (Q j).totalDegree ≤ d) ∧
    ∀ x, (∑ j, eval x (Q j) * (x j - P j)) = eval x f - eval P f

theorem divided_monomial (P : σ → K) (a : σ →₀ ℕ) (c : K) :
    Divided P (monomial a c) (a.degree - 1) := by
  classical
  induction a using Finsupp.induction₂ with
  | zero => exact ⟨fun _ => 0, by simp, by simp [← C_apply]⟩
  | add_single i k a _ nk ih =>
    clear nk
    induction k with
    | zero => simpa using ih
    | succ k hk =>
      let b := a + Finsupp.single i k
      have eq : a + Finsupp.single i (k + 1) = b + Finsupp.single i 1 := by
        rw [Finsupp.single_add,← add_assoc]
      rw [eq,map_add,Finsupp.degree_single,Nat.add_sub_cancel,monomial_add_single,pow_one]
      obtain ⟨Q,hQ,eQ⟩ := hk
      refine ⟨fun j => C (P i) * Q j + if i = j then monomial b c else 0, ?_, ?_⟩
      · intro j
        apply (totalDegree_add ..).trans
        apply max_le
        · refine (totalDegree_mul ..).trans ?_
          rw [totalDegree_C,zero_add]
          exact (hQ _).trans (Nat.sub_le ..)
        split
        · exact totalDegree_monomial_le b c
        simp
      intro x
      simp only [map_add,map_mul,eval_C,eval_X,add_mul,mul_assoc,sum_add_distrib,← mul_sum,eQ]
      simp only [apply_ite (eval x), map_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ,
        ite_true]
      ring

theorem divided_homogeneous (P : σ → K) {d : ℕ} {f : MvPolynomial σ K}
    (hf : f.IsHomogeneous d) : Divided P f (d - 1) := by
  induction hf using IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | add f g _ _ ih jh =>
    obtain ⟨Q,hQ,eQ⟩ := ih
    obtain ⟨R,hR,eR⟩ := jh
    refine ⟨fun j => Q j + R j, fun j => (totalDegree_add ..).trans
      (max_le (hQ j) (hR j)), fun x => ?_⟩
    simp only [map_add,add_mul,sum_add_distrib,eQ,eR]
    ring
  | monomial a c ha =>
    have h : a.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact ha
    rw [← h]
    exact divided_monomial P a c

variable [CharZero K]

theorem quartic_multiplier (P : σ → K) {f : MvPolynomial σ K} (hf : f.IsHomogeneous 4)
    (hP : eval P f ≠ 0) :
    ∃ Q : σ → MvPolynomial (Unit × σ) K,
      (∀ x : σ → K, eval (fun ij => x ij.2) (∑ j, Q j * residual Unit P j) =
        (eval x f - eval P f) / -(eval P f)) ∧
      (∀ i : ℕ, i < 4 → (paired P Q).coeff (Finsupp.single () i) = -1) ∧
      univ.sup (fun j => (Q j).totalDegree) = 3 := by
  let c := -(eval P f)⁻¹
  let g := C c * f
  have hg : g.IsHomogeneous 4 := hf.C_mul c
  have eg : eval P g = -1 := by simp [g,c,hP]
  obtain ⟨R,hR,eR⟩ := divided_homogeneous P hg
  let Q : σ → MvPolynomial (Unit × σ) K := fun j => rename (fun j => ((),j)) (R j)
  have qev (x : σ → K) :
      eval (fun ij => x ij.2) (∑ j, Q j * residual Unit P j) = eval x g - eval P g := by
    rw [← eR]
    simp [Q,residual,eval_rename,Function.comp_def]
  have eq : paired P Q = -(∑ i ∈ range 4, X () ^ i) := by
    apply mul_right_cancel₀ (b := (X () - 1 : MvPolynomial Unit K))
    · intro e
      have e' := congrArg (eval (fun _ => 0)) e
      simp at e'
    rw [neg_mul,geom_sum_mul]
    have hs : linearSum Unit K = X () := by simp [linearSum]
    have ht : paired P Q * (X () - 1) =
        expand (fun _ => P) (∑ j, Q j * residual Unit P j) := by
      simp only [paired, map_sum, map_mul, sum_mul, expand_residual, hs, mul_assoc]
    rw [ht]
    apply MvPolynomial.funext
    intro z
    rw [expand_eval]
    have he : (fun ij : Unit × σ => P ij.2 * z ij.1) = (fun ij => (z () • P) ij.2) := by
      funext ij
      simp [mul_comm]
    rw [he, qev, hg.eval_smul, eg, map_neg, map_sub, map_one, map_pow, eval_X]
    ring
  have co (i : ℕ) (hi : i < 4) : (paired P Q).coeff (Finsupp.single () i) = -1 := by
    rw [eq,coeff_neg,coeff_sum,sum_eq_single_of_mem i (mem_range.mpr hi)]
    · simp [coeff_X_pow]
    intro j _ hj
    rw [coeff_X_pow, ite_eq_right]
    exact fun h => hj (Finsupp.single_injective () h)
  refine ⟨Q, ?_, co, le_antisymm ?_ ?_⟩
  · intro x
    rw [qev]
    simp [g,c,div_eq_mul_inv]
    ring
  · exact Finset.sup_le fun j _ => (totalDegree_rename_le ..).trans (hR j)
  have hm : Finsupp.single () 3 ∈ (paired P Q).support := by
    rw [mem_support_iff,co 3 (by decide)]
    simp
  have h := le_totalDegree hm
  change (Finsupp.single () (3 : ℕ)).degree ≤ _ at h
  rw [Finsupp.degree_single] at h
  refine h.trans (totalDegree_finsetSum_le ?_)
  intro j hj
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,add_zero]
  exact (degree_expand ..).trans (le_sup (f := fun j => (Q j).totalDegree) hj)

end
end PermPaper4Barriers.Grad
