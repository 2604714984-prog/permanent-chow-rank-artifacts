module

public import PermExit1.BridgeScale
public import PermExit1.F2
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

section Selection
variable {I X : Type*} [AddCommGroup X] [Module K X]

def colSpan (K : Type*) [Field K] [Module K X] (v : I → X) (S : Finset I) :=
  Submodule.span K (v '' (S : Set I))

theorem selectLevels (v : I → X) (w : I → ℝ) (S : Finset I) :
    ∃ T ⊆ S, LinearIndepOn K v T ∧ ∀ x : ℝ,
      colSpan K v (T.filter fun i ↦ x < w i) = colSpan K v (S.filter fun i ↦ x < w i) := by
  classical
  induction S using Finset.strongInductionOn
  case _ S ih =>
    rcases eq_empty_or_nonempty S with h0 | h0
    · subst S
      exact ⟨∅,Subset.rfl,by simp,fun _ ↦ rfl⟩
    obtain ⟨a,ha,hw⟩ := exists_min_image S w h0
    obtain ⟨T,hT,hi,hs⟩ := ih _ (erase_ssubset ha)
    have ht := hT.trans (erase_subset a S)
    have all (x : ℝ) (hx : x < w a) (R : Finset I) (hr : R ⊆ S) :
        (R.filter fun i ↦ x < w i) = R :=
      filter_true_of_mem (fun i h ↦ hx.trans_le (hw i (hr h)))
    have rest (x : ℝ) (hx : ¬x < w a) :
        colSpan K v (T.filter fun i ↦ x < w i) = colSpan K v (S.filter fun i ↦ x < w i) := by
      rw [hs]
      congr 1
      ext i
      simp only [mem_filter,mem_erase]
      grind
    have eq : colSpan K v T = colSpan K v (S.erase a) := by
      have h := hs (w a-1)
      rwa [all _ (by linarith) T ht, all _ (by linarith) _ (erase_subset a S)] at h
    have ins : colSpan K v S = Submodule.span K (insert (v a) (v '' (↑(S.erase a) : Set I))) := by
      rw [← Set.image_insert_eq, ← coe_insert, insert_erase ha]
      rfl
    by_cases h : v a ∈ colSpan K v T
    · refine ⟨T,ht,hi,fun x ↦ ?_⟩
      by_cases hx : x < w a
      · rw [all x hx T ht, all x hx S Subset.rfl, ins, eq]
        rw [eq] at h
        exact (Submodule.span_insert_eq_span h).symm
      exact rest x hx
    · refine ⟨insert a T,insert_subset ha ht,by rw [coe_insert]; exact hi.insert h,fun x ↦ ?_⟩
      by_cases hx : x < w a
      · rw [all x hx _ (insert_subset ha ht), all x hx S Subset.rfl, ins]
        unfold colSpan at *
        rw [coe_insert, Set.image_insert_eq, Submodule.span_insert, eq, Submodule.span_insert]
      · rw [filter_insert, ite_eq_right hx]
        exact rest x hx

theorem independentSize {v : I → X} {S : Finset I} (hi : LinearIndepOn K v S) :
    finrank K (colSpan K v S) = S.card := by
  have h := finrank_span_eq_card hi
  unfold colSpan
  rw [Set.image_eq_range, h]
  exact Fintype.card_coe _

end Selection

structure RowBasis (K : Type*) [Field K] (N D : ℕ) where
  r : ℕ
  E : Matrix (Fin r) (Sub (Fin N) D) K
  independent : LinearIndependent K E.row

variable {D : ℕ}

def wordWeight (ξ : Fin n → ℝ) (A : Sub (Fin n) D) := ∑ i ∈ A.val, ξ i

def IndependentCols (E : RowBasis K n D) (I : Finset (Sub (Fin n) D)) :=
  LinearIndepOn K E.E.col I

def PositiveGreedy (E : RowBasis K n D) (ξ : Fin n → ℝ) (I : Finset (Sub (Fin n) D)) :=
  (∀ A ∈ I, 0 < wordWeight ξ A) ∧ ∀ x ≥ (0:ℝ),
    colSpan K E.E.col (I.filter fun A ↦ x < wordWeight ξ A) =
    colSpan K E.E.col (univ.filter fun A ↦ x < wordWeight ξ A)

theorem greedyColumns (E : RowBasis K n D) (ξ : Fin n → ℝ) :
    ∃ I, IndependentCols E I ∧ PositiveGreedy E ξ I ∧ ∀ x ≥ (0:ℝ),
      (I.filter fun A ↦ x < wordWeight ξ A).card =
        finrank K (colSpan K E.E.col (univ.filter fun A ↦ x < wordWeight ξ A)) := by
  obtain ⟨I,hs,hi,he⟩ := selectLevels (K := K) E.E.col (wordWeight ξ)
    (univ.filter fun A ↦ 0 < wordWeight ξ A)
  have h : PositiveGreedy E ξ I := by
    refine ⟨fun _ h ↦ (mem_filter.mp (hs h)).2, fun x hx ↦ ?_⟩
    rw [he,filter_filter]
    congr 1
    ext
    simp only [mem_filter,mem_univ,true_and]
    exact and_iff_right_of_imp (fun h ↦ hx.trans_lt h)
  refine ⟨I,hi,h,fun x hx ↦ ?_⟩
  rw [← h.2 x hx]
  exact (independentSize (hi.mono (show (↑(I.filter fun A ↦ x < wordWeight ξ A) :
    Set (Sub (Fin n) D)) ⊆ I from filter_subset _ _))).symm

def degreeVec (I : Finset (Sub (Fin n) D)) (i : Fin n) : ℝ :=
  ∑ A ∈ I, if i ∈ A.val then 1 else 0

def dot (ξ v : Fin n → ℝ) := ∑ i, ξ i * v i

theorem degreeWeight (I : Finset (Sub (Fin n) D)) (ξ : Fin n → ℝ) :
    dot ξ (degreeVec I) = ∑ A ∈ I, wordWeight ξ A := by
  simp only [dot,degreeVec,mul_sum,mul_ite,mul_one,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  rw [← sum_filter]
  simp [wordWeight]

def degreeHull (E : RowBasis K n D) :=
  convexHull ℝ {v | ∃ I, IndependentCols E I ∧ degreeVec I = v}

def SupportSeparation (n : ℕ) : Prop :=
  ∀ (s : Set (Fin n → ℝ)) (v : Fin n → ℝ),
    (∀ ξ ≠ 0, ∃ x ∈ s, dot ξ v < dot ξ x) → v ∈ interior (convexHull ℝ s)

def sumPos (ξ : Fin n → ℝ) := ∑ i, max (ξ i) 0

theorem positiveSum (ξ : Fin n → ℝ) (hne : ξ ≠ 0) (ht : 0 ≤ ∑ i, ξ i) :
    0 < sumPos ξ := by
  have le (i : Fin n) : 0 ≤ max (ξ i) 0 := le_max_right _ _
  by_contra! h
  have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ ↦ le i)).mp
    (le_antisymm h (sum_nonneg fun i _ ↦ le i))
  have hh (i : Fin n) : ξ i ≤ 0 := (le_max_left _ _).trans_eq (hz i (mem_univ i))
  have he := (sum_eq_zero_iff_of_nonpos (s := univ) (fun i _ ↦ hh i)).mp
    (le_antisymm (sum_nonpos fun i _ ↦ hh i) ht)
  exact hne (funext fun i ↦ he i (mem_univ _))

def InteriorTarget (E : RowBasis K n D) (γ : ℝ) : Prop :=
  ∀ ξ ≠ 0, ∃ I, IndependentCols E I ∧
    dot ξ (fun _ ↦ γ * (n:ℝ)^(D-1)) < dot ξ (degreeVec I)

theorem matroidInterior17 (hd : 1 ≤ D ∧ D ≤ n) (E : RowBasis K n D) (c₂ γ : ℝ)
    (hc : 0 < γ ∧ γ < c₂)
    (hdir : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i, ξ i → sumPos ξ = n →
      ∃ I, PositiveGreedy E ξ I ∧ IndependentCols E I ∧
        c₂*(n:ℝ)^D ≤ ∑ A ∈ I, wordWeight ξ A) :
    InteriorTarget E γ ∧
      (SupportSeparation n → (fun _ ↦ γ * (n:ℝ)^(D-1)) ∈ interior (degreeHull E)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  suffices ht : InteriorTarget E γ by
    refine ⟨ht, fun hs ↦ hs _ _ ?_⟩
    intro ξ hξ
    obtain ⟨I,hI,hlt⟩ := ht ξ hξ
    exact ⟨_,⟨I,hI,rfl⟩,hlt⟩
  intro ξ hξ
  by_cases h : 0 ≤ ∑ i, ξ i
  · let c := (n:ℝ) / sumPos ξ
    have hp := positiveSum ξ hξ h
    have hc' : 0 < c := div_pos hn hp
    let ζ := fun i ↦ c * ξ i
    have ht : 0 ≤ ∑ i, ζ i := by
      unfold ζ
      rw [← mul_sum]
      exact mul_nonneg hc'.le h
    have hz : sumPos ζ = n := by
      unfold sumPos ζ
      simp_rw [show ∀ i, max (c * ξ i) 0 = c * max (ξ i) 0 from
        fun i ↦ by rw [mul_max_of_nonneg _ _ hc'.le, mul_zero]]
      rw [← mul_sum]
      exact div_mul_cancel₀ _ hp.ne'
    obtain ⟨I,_,hi,hw⟩ := hdir ζ ht hz
    refine ⟨I,hi,?_⟩
    have le : (∑ i, ζ i) ≤ n := (sum_le_sum (fun i _ ↦ le_max_left (ζ i) 0)).trans_eq hz
    have mul (v : Fin n → ℝ) : c * dot ξ v = dot ζ v := by simp [dot,ζ,mul_sum,mul_assoc]
    apply lt_of_mul_lt_mul_left _ hc'.le
    rw [mul,mul,degreeWeight]
    refine lt_of_lt_of_le ?_ hw
    unfold dot
    rw [← sum_mul]
    have hg := hc.1
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right le (by positivity)) ?_
    rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hd.1]
    exact mul_lt_mul_of_pos_right hc.2 (by positivity)
  · refine ⟨∅, by simp [IndependentCols], ?_⟩
    rw [degreeWeight, sum_empty]
    unfold dot
    rw [← sum_mul]
    have hg := hc.1
    exact mul_neg_of_neg_of_pos (lt_of_not_ge h) (by positivity)

end PermExit1.F3
