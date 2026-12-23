import PermExit1P2.CircuitImage
import PermExit1P2.SamplingLaw
import PermExit1P2.SamplePlan
import PermExit1P2.GBoardPhysical

/-! The coarse alternative including subset width, and the physical example
after Lemma 6. The latter discharges the powers hypothesis for actual slots. -/
noncomputable section
namespace Paper1
open Perm86.P2 Filter Finset Real
universe u

theorem coarse_alternative :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n),
      (Test2 L → ∀ j : ℕ, window n j →
        density ((Ground.bridge K n).phi L j) ≤ (n:ℝ)^(-12:ℤ)) ∧
      (¬Test2 L → (n:ℝ)/10 < dim (slotSpan L univ) ∧
        totalMean L ∅ (n/32) ≤ 210*log n ∧
        ∀ S : Finset (Fin n), (S.card:ℝ)/33 - 42*log n ≤ dim (slotSpan L S)) := by
  obtain ⟨_,_,N,hN⟩ := sampleUniform (x := 1/4) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with n hn n2 K _ _ L
  obtain ⟨scale,_⟩ := hN n hn
  refine ⟨fun test j hj => coarseSuccess scale (Ground.columns L n2) test j hj, ?_⟩
  intro h
  obtain ⟨a,b⟩ := coarseFailure scale L h
  refine ⟨a,b,?_⟩
  intro S
  have hl : log ((n:ℝ)+1) ≤ 2*log n := by
    have a : (2:ℝ) ≤ n := by exact_mod_cast n2
    rw [← Nat.cast_ofNat (n:=2) (R:=ℝ),← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  linarith only [restrictedWidth L S (p:=49/200) ⟨by norm_num,by norm_num⟩,
    failedMean L h,hl,Nat.cast_nonneg (α:=ℝ) S.card]

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
open MvPolynomial
open PermExit1 (linear Cell Hom Poly act subprod phi_eval pair_perfect)

theorem slot_powers (L : Parent K n) : Circuit.Powers (Ground.bridge K n) L := by
  intro j hj g
  let x : Cell n → K := fun i => g (Pi.single i 1)
  let f : Poly K n →ₐ[K] K := aeval x
  have lin (v : Cell n → K) : f (linear K n v).val = g v := by
    have e : v = ∑ i, v i • Pi.single i (1:K) := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_rhs => rw [e,map_sum]
    rw [PermExit1.linear_apply,map_sum]
    exact sum_congr rfl fun i _ => by simp [f,x]
  obtain ⟨e,he⟩ := pair_perfect K n j
  obtain ⟨a,ha⟩ := e.surjective (f.toLinearMap.comp (homogeneousSubmodule (Cell n) K j).subtype)
  change _ ∈ (if h : j ≤ n then PermExit1.Phi L j h else ⊥)
  rw [dite_eq_left hj]
  refine ⟨a,?_⟩
  funext S
  have m : (subprod L S.val).val ∈ homogeneousSubmodule (Cell n) K j :=
    by
      have h := (subprod L S.val).property
      exact (congrArg (fun d => (subprod L S.val).val ∈ homogeneousSubmodule (Cell n) K d)
        S.property).mp h
  let p : Hom K n j := ⟨_,m⟩
  rw [phi_eval]
  change constantCoeff (act a.val p.val) = _
  rw [← he,ha]
  change f (∏ t ∈ S.val, (linear K n (L t)).val) = _
  rw [map_prod]
  exact prod_congr rfl fun i _ => lin _

theorem circuit_example (t : Fin n) (n2 : 2 ≤ n)
    (A : LocalInput (Ground.bridge K n) (Circuit.columns K t) n2) (x : ℝ) :
    A.B = 0 ∧ forcedMean (Circuit.columns K t) ∅ x = x^n := by
  refine ⟨Circuit.headZero A (slot_powers _) (Ground.columns _ n2),?_⟩
  let L := Circuit.columns K t
  have e : nullity L = dependentEvent L := by
    funext S
    unfold dependentEvent
    by_cases h : S = univ
    · rw [h,Circuit.full,ite_eq_left zero_lt_one]
    have nz : ¬ 0 < nullity L S := fun hn => h ((Circuit.circuit K t S).mp hn)
    rw [ite_eq_right nz]
    exact le_antisymm (le_of_not_gt nz) (nullityNonneg _ _)
  rw [bernForced,compl_empty]
  simpa only [empty_union,← e] using (circuitRate L x (Circuit.circuit K t))

end Paper1
