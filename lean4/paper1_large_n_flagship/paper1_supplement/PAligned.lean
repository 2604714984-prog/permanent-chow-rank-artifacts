import PDirectEquality
import PScalarLower
import PConclusions
/-! Scalar rank and weighted uniqueness first. The cover theorem enters
only in the last conjunct of the joint statement. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 PermExit1.F4_Chi.Kernel Perm86.TopLevel
open Paper1Check Finset MvPolynomial Module Perm86.Merge.W
universe u v
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]

theorem independent_rank (K : Type u) [Field K] [CharZero K] (hn : Passage.start.{u} ≤ n) :
    IsLeast {m | SumOfProducts K n m} (2^(n-1)) := by
  have n3 := (Direct.numerical hn).2.2
  refine ⟨upper_all K (by omega),?_⟩
  intro m h
  obtain ⟨w,L,e⟩ := (ordinary_iff (by omega)).mp h
  simpa only [Fintype.card_fin] using Direct.scalar_lower hn ((raw_iff w L).mp e)

theorem independent_weights (L : ι → Parent K n) (w : ι → K)
    (hn : Passage.start.{u} ≤ n) (len : Fintype.card ι = 2^(n-1))
    (eq : (∑ i, w i • prodForm (L i)) = perm K n) : Weighted w L := by
  have ht := (raw_iff w L).mp eq
  obtain ⟨_,p5,h3⟩ := Direct.numerical hn
  obtain ⟨o,_⟩ := PermExit1P3.partition44 (reads L (by omega : 2 ≤ n)) univ h3
  have result := Direct.run_of_equality hn ht len o
  have d := Direct.equality p5 _ result ht len (Direct.shortest hn len)
  exact ⟨d.1,d.2.1,fun v hv => d.2.2 v ((raw_iff v L).mp hv)⟩

theorem aligned :
    ∃ M W B : ℕ, 3 ≤ B ∧ B ≤ M ∧ W = M ∧
    ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ),
      (2 ≤ n → SumOfProducts K n (2^(n-1))) ∧
      (M ≤ n → IsLeast {m | SumOfProducts K n m} (2^(n-1))) ∧
      ∀ (ι : Type v) [Fintype ι] (L : ι → Parent K n),
        (W ≤ n → Fintype.card ι = 2^(n-1) → ∀ w : ι → K,
          (∑ i, w i • prodForm (L i)) = perm K n → Weighted w L) ∧
        (B ≤ n → D1 (perm K n) ≤ ⨆ i, D1 (prodForm (L i)) → Rigid L) := by
  let M := max N_T.{u} Passage.start.{u}
  refine ⟨M,M,N_T.{u},N_T_spec.1,le_max_left ..,rfl,?_⟩
  intro K _ _ n
  refine ⟨upper_all K,fun h => independent_rank K ((le_max_right ..).trans h),?_⟩
  intro ι _ L
  constructor
  · intro hn len w
    exact independent_weights L w ((le_max_right ..).trans hn) len
  · intro hn h
    have cov := (first_bridge L (T_degree n hn)).mp h
    exact cover_statement L hn ((cover_iff L _).mpr cov)

end Paper1
