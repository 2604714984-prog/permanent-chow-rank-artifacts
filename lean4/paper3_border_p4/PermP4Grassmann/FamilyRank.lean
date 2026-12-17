module

public import PermP4Grassmann.Echelon

/-!
Rank bounds for product-ring points. Pointwise upper bounds are witnessed
by factorizations through a common coordinate space. Pointwise lower bounds
are witnessed by recovering its identity by two matrix multiplications.
Both witnesses transfer along an arbitrary homomorphism to a field.
-/
@[expose] public section
noncomputable section
namespace PermP4Grassmann
open Module LinearMap Matrix

variable {K E : Type*} [Field K] [Field E] {μ ν : Type*} [Fintype μ] [Fintype ν]
    [DecidableEq μ] [DecidableEq ν] {S : Type*}

namespace Family

omit [Fintype μ] [DecidableEq μ] in
/-- A factorization through r coordinates, allowing rank strictly less than r. -/
theorem factors (M : Matrix μ ν K) {r : ℕ} (hr : M.rank ≤ r) :
    ∃ U : Matrix μ (Fin r) K, ∃ V : Matrix (Fin r) ν K, U * V = M := by
  let A := M.mulVecLin
  have hd : finrank K (LinearMap.range A) ≤ finrank K (Fin r → K) := by
    rw [finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (ker_eq_bot.mpr hf)
  refine ⟨(A.range.subtype.comp g).toMatrix', (f.comp A.rangeRestrict).toMatrix', ?_⟩
  apply Matrix.mulVec_injective
  funext x
  have he : g (f (A.rangeRestrict x)) = A.rangeRestrict x :=
    LinearMap.congr_fun hg (A.rangeRestrict x)
  rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.comp_apply, LinearMap.comp_apply, he]
  rfl

omit [DecidableEq ν] in
/-- An r-dimensional identity extracted from a matrix of rank at least r. -/
theorem extracts (M : Matrix μ ν K) {r : ℕ} (hr : r ≤ M.rank) :
    ∃ L : Matrix (Fin r) μ K, ∃ R : Matrix ν (Fin r) K, L * M * R = 1 := by
  let A := M.mulVecLin
  have hd : finrank K (Fin r → K) ≤ finrank K (LinearMap.range A) := by
    rw [finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  let e := A.range.subtype.comp f
  have hi : Function.Injective e := A.range.subtype_injective.comp hf
  obtain ⟨g, hg⟩ := e.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨t, ht⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  refine ⟨g.toMatrix', (t.comp f).toMatrix', ?_⟩
  apply Matrix.mulVec_injective
  funext x
  have he : A.rangeRestrict (t (f x)) = f x := LinearMap.congr_fun ht (f x)
  have hp : M *ᵥ t (f x) = e x := congrArg Subtype.val he
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, hp, Matrix.one_mulVec]
  exact LinearMap.congr_fun hg x

def specialize (w : (S → K) →+* E) (M : S → Matrix μ ν K) : Matrix μ ν E :=
  Matrix.of fun i j => w (fun s => M s i j)

omit [Fintype μ] [DecidableEq μ] [DecidableEq ν] in
theorem specialize_mul {κ : Type*} (w : (S → K) →+* E)
    (M : S → Matrix μ ν K) (N : S → Matrix ν κ K) :
    specialize w (fun s => M s * N s) = specialize w M * specialize w N := by
  ext i j
  have h : (fun s => (M s * N s) i j) =
      ∑ k, (fun s => M s i k * N s k j) := by
    funext s
    rw [Matrix.mul_apply, Finset.sum_apply]
  simp only [specialize, Matrix.of_apply, h, map_sum]
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ =>
    map_mul w (fun s => M s i k) (fun s => N s k j)

omit [Fintype μ] in
theorem specialize_one (w : (S → K) →+* E) :
    specialize w (fun _ => (1 : Matrix μ μ K)) = 1 := by
  ext i j
  by_cases h : i = j
  · simp only [specialize, Matrix.of_apply, Matrix.one_apply, h, ite_true]
    exact map_one w
  · simp only [specialize, Matrix.of_apply, Matrix.one_apply, h, ite_false]
    exact map_zero w

end Family

open Family

omit [Fintype μ] [DecidableEq μ] in
theorem family_rank_le (w : (S → K) →+* E) (M : S → Matrix μ ν K) {r : ℕ}
    (h : ∀ s, (M s).rank ≤ r) :
    (Matrix.of fun i j => w (fun s => M s i j)).rank ≤ r := by
  choose U V H using fun s => factors (M s) (h s)
  have hm : (fun s => U s * V s) = M := funext H
  change (specialize w M).rank ≤ r
  rw [← hm, specialize_mul]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((specialize w U).rank_le_card_width.trans (Fintype.card_fin r).le)

omit [DecidableEq ν] in
theorem family_rank_ge (w : (S → K) →+* E) (M : S → Matrix μ ν K) {r : ℕ}
    (h : ∀ s, r ≤ (M s).rank) :
    r ≤ (Matrix.of fun i j => w (fun s => M s i j)).rank := by
  choose L R H using fun s => extracts (M s) (h s)
  have hm : (fun s => L s * M s * R s) = (fun _ => 1) := funext H
  have he := congrArg (specialize w) hm
  rw [specialize_mul, specialize_mul, specialize_one] at he
  change r ≤ (specialize w M).rank
  calc
    r = (1 : Matrix (Fin r) (Fin r) E).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (specialize w L * specialize w M * specialize w R).rank := congrArg Matrix.rank he.symm
    _ ≤ (specialize w L * specialize w M).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (specialize w M).rank := Matrix.rank_mul_le_right _ _

theorem family_rank_eq (w : (S → K) →+* E) (M : S → Matrix μ ν K) {r : ℕ}
    (h : ∀ s, (M s).rank = r) :
    (Matrix.of fun i j => w (fun s => M s i j)).rank = r :=
  le_antisymm (family_rank_le w M fun s => (h s).le) (family_rank_ge w M fun s => (h s).ge)

end PermP4Grassmann
