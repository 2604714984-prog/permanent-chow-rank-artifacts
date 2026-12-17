module
public import PermPaper4Barriers.Young
public import PermPaper4Barriers.BandTheorem

noncomputable section
open Finset Module MvPolynomial LinearMap
namespace PermPaper4Barriers.Young
open Band
@[expose] public section

variable {n h : ℕ} {K A B : Type} [Field K] [CharZero K] [Fintype A] [Fintype B]

def rowZero (K : Type) [Field K] (n : ℕ) : Slots n → K :=
  fun p => if p.2.1.val = 0 ∧ p.1 = p.2.2 then 1 else 0

variable (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K)

def origin := (N (Grad.splitForm (rowZero K n))).mulVecLin

def outgoing (L : Sign n → (B → K) ≃ₗ[K] (B → K)) (s : Sign n) :
    LinearMap.range (origin N) →ₗ[K] (B → K) :=
  (L s).toLinearMap.comp (LinearMap.range (origin N)).subtype

def incoming (R : Sign n → (A → K) ≃ₗ[K] (A → K)) :
    (A → K) →ₗ[K] (Sign n → LinearMap.range (origin N)) :=
  LinearMap.pi fun s => (origin N).rangeRestrict.comp (R s).symm.toLinearMap

def shearCovariant (L : Sign n → (B → K) ≃ₗ[K] (B → K))
    (R : Sign n → (A → K) ≃ₗ[K] (A → K)) : Prop :=
  ∀ s x, (N (Grad.splitForm (grid K n s))).mulVecLin (R s x) = L s (origin N x)

omit [Fintype B] in
theorem signed_rank (L : Sign n → (B → K) ≃ₗ[K] (B → K))
    (R : Sign n → (A → K) ≃ₗ[K] (A → K)) (hcov : shearCovariant N L R) :
    (N (Grad.target K n)).rank =
      finrank K (LinearMap.range ((Young.signed (outgoing N L)).comp (incoming N R))) := by
  rw [← grid_rank N,Matrix.rank]
  apply congrArg (fun f : (A → K) →ₗ[K] (B → K) => finrank K (LinearMap.range f))
  apply LinearMap.ext
  intro x
  change (∑ s : Sign n, chi K univ s • N (Grad.splitForm (grid K n s))).mulVecLin x =
    ∑ s : Sign n, chi K univ s • L s (origin N ((R s).symm x))
  rw [Matrix.mulVecLin_apply,Matrix.sum_mulVec]
  apply sum_congr rfl
  intro s _
  rw [Matrix.smul_mulVec,← hcov,LinearEquiv.apply_symm_apply]
  rfl

omit [Fintype B] [CharZero K] in
theorem orbit_low {v : LinearMap.range (origin N)} (hn : 128 ≤ n)
    (L : Sign n → (B → K) ≃ₗ[K] (B → K)) (i : B)
    {ι : Type} [Fintype ι] (d : ι → ℕ)
    (P Q : ι → MvPolynomial (Fin (n-1)) K)
    (hd : ∀ j, (n+1)/2 - cut n ≤ d j ∧ d j ≤ n)
    (hp : ∀ j, (P j).totalDegree ≤ n - d j)
    (hq : ∀ j, (Q j).totalDegree < cut n)
    (he : ∀ s, L s v.val i = ∑ j, eval (bit K s) (P j) * eval (bit K s) (Q j)) :
    ∃ p : MvPolynomial (Fin (n-1)) K, p.totalDegree + cut n + 1 ≤ n ∧
      ∀ s, outgoing N L s v i = eval (bit K s) p := by
  refine ⟨∑ j, P j * Q j,?_,?_⟩
  · have hb : (∑ j, P j * Q j).totalDegree ≤ n - cut n - 1 := by
      apply totalDegree_finsetSum_le
      intro j _
      have := totalDegree_mul (P j) (Q j)
      have := hd j
      have := hp j
      have := hq j
      unfold cut at *
      omega
    unfold cut at *
    omega
  · intro s
    rw [map_sum]
    simpa only [map_mul] using! he s

variable {V F G : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] [AddCommGroup G] [Module K G]
    {ι : Type} {s : Finset ι} {p : ι → Group}

/-- Physical permanent and actual split-rank denominator. Representation inputs
are explicit: this is the reduction after the Pieri and slot constructions. -/
theorem permanent_reduction (hn : 128 ≤ n) (hh : h ≤ n^2 / 1024)
    (hne : N ≠ 0) (hb : budget s p h)
    (L : Sign n → (B → K) ≃ₗ[K] (B → K)) (R : Sign n → (A → K) ≃ₗ[K] (A → K))
    (hcov : shearCovariant N L R)
    (C : Sym (Fin (n-1)) (cut n) → V →ₗ[K] F) (S : V →ₗ[K] G)
    (hV : singleSum n (slots n) s p ≤ 2 * finrank K V)
    (hC : ∀ y, (finrank K (LinearMap.range (family C y)) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * finrank K V)
    (hS : (finrank K (LinearMap.range S) : ℝ) ≤
      2 * (1 / 40 : ℝ)^(cut n) * singleSum n (n^2) s p)
    (hE : (finrank K (LinearMap.range (origin N)) : ℝ) ≤ singleSum n (n^2) s p)
    (lift : V →ₗ[K] (A → K)) (hi : Function.Injective ((origin N).comp lift))
    (horb : ∀ x ∈ survivors n C S, ∀ i, ∃ (r : ℕ) (d : Fin r → ℕ)
      (P Q : Fin r → MvPolynomial (Fin (n-1)) K),
      (∀ j, (n+1)/2 - cut n ≤ d j ∧ d j ≤ n) ∧
      (∀ j, (P j).totalDegree ≤ n - d j) ∧ (∀ j, (Q j).totalDegree < cut n) ∧
      ∀ t, L t (origin N (lift x)) i = ∑ j, eval (bit K t) (P j) * eval (bit K t) (Q j)) :
    Band.quotient N ≤ (2:ℝ)^(n-1) - (2:ℝ)^((n:ℝ)/10) := by
  let f := (origin N).rangeRestrict.comp (lift.comp (survivors n C S).subtype)
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (hi (congrArg Subtype.val e))
  have hl : lowDegree f (outgoing N L) := by
    intro x i
    obtain ⟨r,d,P,Q,hd,hp,hq,he⟩ := horb x.val x.property i
    exact orbit_low N hn L i d P Q hd hp hq he
  have hd : finrank K (LinearMap.range (origin N)) ≤ splitRank N :=
    le_csSup (rank_bdd N) (Set.mem_range_self (rowZero K n))
  have hpos : 0 ≤ (2:ℝ)^(n-1) - (2:ℝ)^((n:ℝ)/10) := by
    rw [sub_nonneg,← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    linarith [show (128:ℝ) ≤ n by exact_mod_cast hn]
  rw [Band.quotient,signed_rank N L R hcov,div_le_iff₀ (by exact_mod_cast splitRank_pos N hne)]
  by_cases hr : 0 < finrank K (LinearMap.range (origin N))
  · have e := quadratic_rank_reduction hn hh hb C S hV hC hS hE hr f hf (outgoing N L) hl
      (incoming N R)
    exact ((div_le_iff₀ (by exact_mod_cast hr)).mp e).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hd) hpos)
  have e := signed_loss hn hf hl (incoming N R)
  rw [Nat.eq_zero_of_not_pos hr,mul_zero] at e
  rw [Nat.eq_zero_of_le_zero ((Nat.le_add_right _ _).trans e),Nat.cast_zero]
  exact mul_nonneg hpos (by positivity)

end
end PermPaper4Barriers.Young
