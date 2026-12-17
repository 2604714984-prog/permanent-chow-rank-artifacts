module

public import PermPaper4Barriers.GradModel

open Finset MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Grad
@[expose] public section

variable {K ι σ : Type} [Field K] [CharZero K] [Fintype ι] {B : ℕ} {T : Set (σ → K)}

/-- The affine secant cone as the polynomial closure of sums over K. -/
def secantCone (ι : Type) [Fintype ι] (T : Set (σ → K)) : Set (σ → K) :=
  { y | ∀ f : MvPolynomial σ K,
    (∀ x : ι → σ → K, (∀ i, x i ∈ T) → eval (∑ i, x i) f = 0) → eval y f = 0 }

def sumInputs (ι : Type) [Fintype ι] (j : σ) : MvPolynomial (ι × σ) K := ∑ i, X (i,j)

omit [CharZero K] in
theorem sumInputs_eval (x : ι → σ → K) (f : MvPolynomial σ K) :
    eval (fun ij => x ij.1 ij.2) (aeval (sumInputs ι) f) = eval (∑ i, x i) f := by
  change aeval (fun ij : ι × σ => x ij.1 ij.2) (aeval (sumInputs ι) f) = aeval (∑ i, x i) f
  rw [comp_aeval_apply]
  congr 2
  funext j
  simp [sumInputs, Finset.sum_apply]

theorem sumInputs_diagonal (ι : Type) [Fintype ι] (q : σ → K) (f : MvPolynomial σ K)
    {d : ℕ} (hf : f.IsHomogeneous d) :
    expand (fun _ => q) (aeval (sumInputs ι) f) =
      C (eval q f) * (linearSum ι K) ^ d := by
  apply MvPolynomial.funext
  intro z
  rw [expand_eval, sumInputs_eval (fun i j => q j * z i), map_mul, map_pow, eval_C]
  have he : (∑ i, fun j => q j * z i) = (eval z (linearSum ι K)) • q := by
    funext j
    simp [Finset.sum_apply,linearSum,mul_sum,mul_comm]
  rw [he,hf.eval_smul,mul_comm]

/-- Transport and top-coefficient extraction with a degree-dependent complementary power
of the sum of the scaling variables. This handles mixed total degrees as well. -/
theorem secant_total (ι : Type) [Fintype ι] (hc : Faithful B T)
    (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T)
    (f : MvPolynomial σ K) (hd : f.totalDegree ≤ B * Fintype.card ι)
    (hz : ∀ x : ι → σ → K, (∀ i, x i ∈ T) → eval (∑ i, x i) f = 0) : f = 0 := by
  classical
  have decomp := sum_homogeneousComponent f
  refine decomp.symm.trans (sum_eq_zero ?_)
  intro d hd'
  have hdn := Nat.le_of_lt_succ (mem_range.mp hd')
  let N := B * Fintype.card ι
  have hdN : d ≤ N := hdn.trans hd
  apply MvPolynomial.funext
  intro q
  rw [map_zero]
  have ht : Truncated B (expand (fun _ => q) (aeval (sumInputs ι) f)) :=
    fun a ha => transport hc hs _ (fun x hx => by rw [sumInputs_eval, hz x hx]) a ha _
  let a : ι →₀ ℕ := boxIndex B (fun _ => ⟨B, Nat.lt_succ_self B⟩)
  have mass : a.sum (fun _ m => m) = N := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ _ : ι, B) = N
    simp [N, mul_comm]
  have h := trunc_mul ht (linearSum ι K ^ (N - d)) a (fun _ => le_rfl)
  rw [← decomp, map_sum, map_sum, sum_mul, coeff_sum, sum_eq_single_of_mem d hd'] at h
  · rw [sumInputs_diagonal ι q _ (homogeneousComponent_isHomogeneous ..), mul_assoc,
      ← pow_add, Nat.add_sub_of_le hdN, coeff_C_mul, linearSum, coeff_sum_X_pow_of_fintype,
      ite_eq_left mass] at h
    exact (mul_eq_zero.mp h).resolve_right (multinomial_formula _).2
  intro i _ hi
  rw [sumInputs_diagonal ι q _ (homogeneousComponent_isHomogeneous ..), mul_assoc,
    ← pow_add, coeff_C_mul, linearSum, coeff_sum_X_pow_of_fintype, mass, ite_eq_right (by omega),
    Nat.cast_zero, mul_zero]

theorem secant_faithful (ι : Type) [Fintype ι] (hc : Faithful B T)
    (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T) :
    Faithful (B * Fintype.card ι) (secantCone ι T) := by
  intro f d hd hf hz
  exact secant_total ι hc hs f (hf.totalDegree_le.trans hd) fun x hx =>
    hz _ (fun _ hv => hv x hx)

omit [CharZero K] in
theorem translate_degree (P : σ → K) (f : MvPolynomial σ K) :
    (aeval (fun j => X j - C (P j) : σ → MvPolynomial σ K) f).totalDegree ≤ f.totalDegree := by
  change (eval₂ C (fun j => X j - C (P j) : σ → MvPolynomial σ K) f).totalDegree ≤ _
  rw [eval₂_eq]
  apply totalDegree_finsetSum_le
  intro a ha
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree ha))
  apply sum_le_sum
  intro i _
  refine (totalDegree_pow ..).trans ?_
  refine le_trans (Nat.mul_le_mul_left _ (totalDegree_sub ..)) ?_
  simp

theorem pure_residual (hc : Faithful B T)
    (hs : ∀ y ∈ T, ∀ t : K, (fun j => y j * t) ∈ T)
    (P : σ → K) (f : MvPolynomial σ K) (h0 : constantCoeff f = 0)
    (hd : f.totalDegree ≤ B * Fintype.card ι) :
    ¬ IdentityOn T (aeval (residual ι P) f) := by
  intro h
  let g := aeval (fun j => X j - C (P j) : σ → MvPolynomial σ K) f - 1
  have hgd : g.totalDegree ≤ B * Fintype.card ι :=
    (totalDegree_sub ..).trans (max_le ((translate_degree P f).trans hd) (by simp))
  have hgz : g = 0 := by
    apply secant_total ι hc hs _ hgd
    intro x hx
    rw [show g = _ from rfl, map_sub, map_one, sub_eq_zero]
    specialize h x hx
    change aeval (fun ij : ι × σ => x ij.1 ij.2) (aeval (residual ι P) f) = 1 at h
    change aeval (∑ i, x i) (aeval (fun j => X j - C (P j) : σ → MvPolynomial σ K) f) = 1
    rw [comp_aeval_apply] at h ⊢
    simpa [residual,Finset.sum_apply] using h
  have he := congrArg (aeval P) hgz
  simp [g,h0] at he

variable {I : Type} [Fintype I] {n : ℕ} (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

theorem gradient_secant (m : ℕ) (hn : 2 ≤ n) (hc : Faithful B (Set.range (node e))) :
    Faithful (B * m) (secantCone (Fin m) (Set.range (node e))) := by
  simpa using secant_faithful (Fin m) hc (cone e (by omega))

theorem open_pure_residual (hn : 2 ≤ n) (hc : Faithful B (Set.range (node e)))
    (P : Forms I K n) (f : MvPolynomial σ K) (h0 : constantCoeff f = 0)
    (hd : f.totalDegree ≤ B * Fintype.card ι)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0) :
    ¬ ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
        (aeval (residual ι (coords e P)) f) = 1 := by
  intro h
  exact pure_residual hc (cone e (by omega)) _ f h0 hd
    (extend_from_slots (allSlots e) g hg _ (slot_surjection e) h)

end
end PermPaper4Barriers.Grad
