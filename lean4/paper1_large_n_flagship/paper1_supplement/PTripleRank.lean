import PInterleave
import Mathlib.LinearAlgebra.Projection

/-! A triple means a square-free cubic monomial on the ten-by-ten board.
Its coefficient is recovered by the actual differential pairing. -/
noncomputable section
namespace Paper1.Interleaved
open Finset Module MvPolynomial PermExit1
variable {K : Type*} [Field K]

def valid (H : Family) := ∀ S ∈ H, S.card = 3 ∧ ∀ i ∈ S, i < 100
def loc (i : ℕ) : Cell 10 := finProdFinEquiv.symm (Fin.ofNat 100 i)
def word (S : Cells) : Idx 10 := ∑ i ∈ S, Finsupp.single (loc i) 1

theorem read_bit {S : Cells} (hs : ∀ i ∈ S, i < 100) (g : Cell 10) :
    word S g = if (finProdFinEquiv g).val ∈ S then 1 else 0 := by
  simp only [word,Finsupp.finsetSum_apply,Finsupp.single_apply]
  trans ∑ i ∈ S, if i = (finProdFinEquiv g).val then (1:ℕ) else 0
  swap
  · simp
  refine Finset.sum_congr rfl fun i hi => ?_
  have e : loc i = g ↔ i = (finProdFinEquiv g).val := by
    rw [loc, Equiv.symm_apply_eq, ← Fin.val_inj]
    simp [Fin.ofNat, Nat.mod_eq_of_lt (hs i hi)]
  simp [e]

theorem word_inj {H : Family} (h : valid H) :
    Function.Injective (fun S : H => word S.val) := by
  intro S U e
  apply Subtype.ext
  have a := (h S.val S.property).2
  have b := (h U.val U.property).2
  ext i
  by_cases hi : i < 100
  · have p : (finProdFinEquiv (loc i)).val = i := by
      simp [loc,Fin.ofNat,Nat.mod_eq_of_lt hi]
    have q := congrArg (fun w : Idx 10 => w (loc i)) e
    change word S.val (loc i) = word U.val (loc i) at q
    rw [read_bit a,read_bit b,p] at q
    by_cases u : i ∈ S.val <;> by_cases v : i ∈ U.val <;> simp [u,v] at q ⊢
  · exact ⟨fun u => (hi (a _ u)).elim,fun v => (hi (b _ v)).elim⟩

theorem monomial_read (p : Op K 10 3) (S : Cells) (h : ∀ i ∈ S, i < 100) :
    constantCoeff (act p.val (∏ i ∈ S, X (loc i))) = p.val.coeff (word S) := by
  have z : (∏ i ∈ S, (X (loc i) : Poly K 10)) = monomial (word S) 1 := by
    simpa [X,word] using
      (monomial_sum_prod S (fun i => Finsupp.single (loc i) 1) (fun _ => (1:K))).symm
  rw [z,act_swap_constant,act_diag]
  have e (g : Cell 10) : (word S g).factorial = 1 := by rw [read_bit h]; split <;> rfl
  simp [e]

def readings (K : Type*) [Field K] (H : Family) : Op K 10 3 →ₗ[K] (↥H → K) where
  toFun q S := q.val.coeff (word S.val)
  map_add' x y := by ext S; simp
  map_smul' x y := by ext S; simp

theorem surject {H : Family} (h : valid H) : Function.Surjective (readings K H) := by
  intro v
  let q : Op K 10 3 := ⟨∑ S : H, monomial (word S.val) (v S), by
    apply IsHomogeneous.sum
    intro S _
    apply isHomogeneous_monomial
    simp [word, Finsupp.degree_single, (h S.val S.property).1]⟩
  refine ⟨q,?_⟩
  ext S
  change (∑ U : H, monomial (word U.val) (v U)).coeff (word S.val) = _
  rw [coeff_sum,sum_eq_single S]
  · simp
  · intro U _ hne
    rw [coeff_monomial,ite_eq_right_iff]
    exact fun g => (hne (word_inj h g)).elim
  · simp

def high := T A ∪ T C' ∪ T D
theorem valid_high : valid high := by
  have ha : ∀ i ∈ A, i < 100 := by decide
  have hc : ∀ i ∈ C', i < 100 := by decide
  have hd : ∀ i ∈ D, i < 100 := by decide
  intro S hS
  simp only [high,T,mem_union,mem_powersetCard] at hS
  rcases hS with (⟨h,rfl'⟩|⟨h,rfl'⟩)|⟨h,rfl'⟩
  · exact ⟨rfl',fun i hi => ha _ (h hi)⟩
  · exact ⟨rfl',fun i hi => hc _ (h hi)⟩
  · exact ⟨rfl',fun i hi => hd _ (h hi)⟩

abbrev U (K : Type*) := (↥(T A) → K) × (↥(T C') → K) × (↥(T D) → K)
def incA : ↥(T A) → ↥high := fun i => ⟨i.val,by simp [high,i.property]⟩
def incC : ↥(T C') → ↥high := fun i => ⟨i.val,by simp [high,i.property]⟩
def incD : ↥(T D) → ↥high := fun i => ⟨i.val,by simp [high,i.property]⟩

def splitReadings (K : Type*) [Field K] : (↥high → K) →ₗ[K] U K where
  toFun f := (f ∘ incA, f ∘ incC, f ∘ incD)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_inj : Function.Injective (splitReadings K) := by
  intro x y h
  funext i
  rcases i with ⟨S,hS⟩
  simp only [high,mem_union] at hS
  rcases hS with (ha|hc)|hd
  · exact congrFun (congrArg Prod.fst h) ⟨S,ha⟩
  · exact congrFun (congrArg (fun t => t.2.1) h) ⟨S,hc⟩
  · exact congrFun (congrArg (fun t => t.2.2) h) ⟨S,hd⟩

def evalHigh (K : Type*) [Field K] := (splitReadings K).comp (readings K high)

theorem joint_rank (K : Type*) [Field K] :
    finrank K (LinearMap.range (evalHigh K)) = 356 := by
  rw [evalHigh,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (surject valid_high)),
    LinearMap.finrank_range_of_inj split_inj,finrank_pi,Fintype.card_coe]
  exact high_first.2

theorem kernel_four (P : U K →ₗ[K] U K)
    (h : LinearMap.range P = LinearMap.range (evalHigh K)) :
    finrank K (LinearMap.ker P) = 4 := by
  have r := P.finrank_range_add_finrank_ker
  obtain ⟨ha,_,hc,hd,_⟩ := overlap_counts
  rw [h,joint_rank] at r
  have e : finrank K (U K) = 360 := by
    simp [U,finrank_prod,ha,hc,hd]
  omega

theorem exists_projection (K : Type*) [Field K] :
    ∃ P : U K →ₗ[K] U K, P.comp P = P ∧ LinearMap.range P = LinearMap.range (evalHigh K) ∧
      finrank K (LinearMap.ker P) = 4 := by
  let V := LinearMap.range (evalHigh K)
  obtain ⟨W,h⟩ := V.exists_isCompl
  let P := V.projection W h
  have e : LinearMap.range P = V := Submodule.range_projection h
  refine ⟨P,?_,e,kernel_four P e⟩
  apply LinearMap.ext
  intro x
  exact Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h x)

end Paper1.Interleaved
