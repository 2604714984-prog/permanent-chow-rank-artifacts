import PStatements
import PExact

/-! The three main conclusions in one statement, using ordinary polynomials,
including coefficient absorption and the thresholds at each universe. -/
noncomputable section
namespace Paper1
open PermExit1 PermExit1.F4_0 PermExit1.F4_Chi.Kernel Perm86.TopLevel
open Paper1Check Finset MvPolynomial Module
universe u v
variable {K : Type u} [Field K] {n m : ℕ} {ι : Type v} [Fintype ι]

def SumOfProducts (K : Type u) [Field K] (n m : ℕ) : Prop :=
  ∃ L : Fin m → Fin n → (Fin n × Fin n) → K,
    (∑ i, ∏ t, ∑ g, L i t g • X g) =
      (∑ σ : Equiv.Perm (Fin n), ∏ a, X (a, σ a) : MvPolynomial (Fin n × Fin n) K)

theorem absorb (hn : 1 ≤ n) (k : K) (L : Parent K n) :
    ∃ L' : Parent K n, prodForm L' = k • prodForm L := by
  let z : Fin n := ⟨0,hn⟩
  let L' : Parent K n := fun t => if t = z then k • L t else L t
  refine ⟨L',?_⟩
  change (∏ t, (linear K n (L' t)).val) = k • ∏ t, (linear K n (L t)).val
  rw [← mul_prod_erase _ _ (mem_univ z), ← mul_prod_erase _ (fun t => (linear K n (L t)).val)
    (mem_univ z)]
  have e : ∏ t ∈ univ.erase z, (linear K n (L' t)).val =
      ∏ t ∈ univ.erase z, (linear K n (L t)).val :=
    prod_congr rfl fun t ht => by simp [L',(mem_erase.mp ht).1]
  rw [e]
  simp [L']

theorem ordinary_iff (hn : 1 ≤ n) :
    SumOfProducts K n m ↔
      ∃ (w : Fin m → K) (L : Fin m → Parent K n), (∑ i, w i • prodForm (L i)) = perm K n := by
  constructor
  · rintro ⟨L,h⟩
    exact ⟨fun _ => 1,L,by simpa only [one_smul] using (show ∑ i, prodForm (L i) = perm K n from h)⟩
  · rintro ⟨w,L,h⟩
    choose A eq using fun i => absorb hn (w i) (L i)
    exact ⟨A,(sum_congr rfl fun i _ => eq i).trans h⟩

theorem upper_all (K : Type u) [Field K] [CharZero K] (hn : 2 ≤ n) :
    SumOfProducts K n (2^(n-1)) := by
  obtain ⟨a,ha⟩ := glynn_upper K n hn
  exact (ordinary_iff (by omega)).mpr ⟨a.w,a.L,(raw_iff _ _).mpr ha⟩

theorem ordinary_rank (K : Type u) [Field K] [CharZero K] (hn : N_M.{u} ≤ n) :
    IsLeast {m | SumOfProducts K n m} (2^(n-1)) := by
  have := N_M_spec.{u}.1.trans hn
  refine ⟨upper_all K (by omega),?_⟩
  intro m h
  obtain ⟨w,L,e⟩ := (ordinary_iff (by omega)).mp h
  exact (rank_statement hn).2 m w L e

theorem first_bridge (L : ι → Parent K n) (hn : 1 ≤ n) :
    D1 (perm K n) ≤ ⨆ i, D1 (prodForm (L i)) ↔ T0 L hn := by
  rw [← cover_iff L hn,sum_spaces]
  simp [D1,firsts]

def Weighted (w : ι → K) (L : ι → Parent K n) :=
  Complete L univ ∧
  (∀ c : LineData L univ, Function.Bijective c.s → ∀ i : (univ : Finset ι),
    ((2^(n-1) : ℕ) : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
      ∏ a, rowSign K (c.s i) a) ∧
  ∀ v : ι → K, (∑ i, v i • prodForm (L i)) = perm K n → v = w

def Rigid (L : ι → Parent K n) :=
  2^(n-1) ≤ Fintype.card ι ∧ (Fintype.card ι = 2^(n-1) →
    (∀ i, prodForm (L i) ≠ 0) ∧ Complete L univ ∧
    finrank K (LinearMap.ker (addImages (fun i => T (prodForm (L i))))) = n-1 ∧
    finrank K (LinearMap.ker (addImages (fun i => Y (prodForm (L i))))) = n-1)

theorem paper_one :
    ∃ M W B : ℕ, 3 ≤ B ∧ B ≤ M ∧ W = M ∧
    ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ),
      (2 ≤ n → SumOfProducts K n (2^(n-1))) ∧
      (M ≤ n → IsLeast {m | SumOfProducts K n m} (2^(n-1))) ∧
      ∀ (ι : Type v) [Fintype ι] (L : ι → Parent K n),
        (W ≤ n → Fintype.card ι = 2^(n-1) → ∀ w : ι → K,
          (∑ i, w i • prodForm (L i)) = perm K n → Weighted w L) ∧
        (B ≤ n → D1 (perm K n) ≤ ⨆ i, D1 (prodForm (L i)) → Rigid L) := by
  refine ⟨N_M.{u},N_W.{u},N_T.{u},N_T_spec.1,thresholds.2.1,rfl,?_⟩
  intro K _ _ n
  refine ⟨upper_all K,ordinary_rank K,?_⟩
  intro ι _ L
  constructor
  · intro hn len w h
    obtain ⟨c,hc,_⟩ := weights_statement w L hn len h
    exact ⟨⟨c,hc⟩,any_coordinates w L (N_W_spec.1.trans hn) h,
      fun v hv => fixed_family_unique v w L hn len hv h⟩
  · intro hn h
    have cov := (first_bridge L (T_degree n hn)).mp h
    exact cover_statement L hn ((cover_iff L _).mpr cov)

end Paper1
