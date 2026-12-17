module
public import PermPaper4Barriers.BandFourier
public import PermPaper4Barriers.BandLinear
public import Mathlib.Data.Matrix.Block

open Finset Matrix MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {K A B J : Type} [Field K] [Fintype J] [DecidableEq J] {n a : ℕ}

abbrev Mode (n : ℕ) (k : J → ℕ) := Σ j, Short n (k j)

def modes (K : Type) [Field K] (n : ℕ) (k : J → ℕ) :
    Matrix (J × Sign n) (Mode n k) K :=
  Matrix.of fun p q => if p.1 = q.1 then chi K q.2.val p.2 else 0

theorem gram (n : ℕ) (k : J → ℕ) :
    (modes K n k)ᵀ * modes K n k = (2:K)^(n-1) • (1 : Matrix (Mode n k) _ K) := by
  ext ⟨i,t⟩ ⟨j,u⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp only [transpose_apply,modes,of_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [chi_orth,Subtype.ext_iff]
  · simp [h]

variable [CharZero K]

theorem modes_rank (K : Type) [Field K] [CharZero K] (n : ℕ) (k : J → ℕ) :
    (modes K n k).rank = Fintype.card (Mode n k) := by
  have h := rank_mul_le_right (modes K n k)ᵀ (modes K n k)
  rw [gram,rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
    (show (2:K)^(n-1) ≠ 0 from pow_ne_zero _ (by norm_num))),rank_one] at h
  exact le_antisymm (rank_le_card_width _) h

def glue (n : ℕ) (M : Sign n → Matrix J J K) :=
  blockDiagonal (fun s : Sign n => chi K univ s • M s)

omit [CharZero K] in
theorem glue_inv (M : Sign n → Matrix J J K) (hm : ∀ s, (M s).det ≠ 0) :
    glue n M * glue n (fun s => (M s)⁻¹) = 1 := by
  unfold glue
  rw [← blockDiagonal_mul]
  have he : (fun s : Sign n => (chi K univ s • M s) * (chi K univ s • (M s)⁻¹)) = 1 := by
    funext s
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,chi_self,one_smul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm s))]
    rfl
  rw [he,blockDiagonal_one]

omit [CharZero K] in
theorem dual_entry (M : Sign n → Matrix J J K) (l : J → ℕ)
    (q : Mode n l) (j : J) (s : Sign n) :
    ((modes K n l)ᵀ * glue n M) q (j,s) = chi K univ s * (chi K q.2.val s * M s q.1 j) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp [modes,glue,blockDiagonal_apply,ite_mul,mul_ite]
  ring

theorem dual_rank (M : Sign n → Matrix J J K) (l : J → ℕ) (hm : ∀ s, (M s).det ≠ 0) :
    ((modes K n l)ᵀ * glue n M).rank = Fintype.card (Mode n l) := by
  have h := rank_mul_le_left ((modes K n l)ᵀ * glue n M) (glue n (fun s => (M s)⁻¹))
  rw [Matrix.mul_assoc,glue_inv M hm,Matrix.mul_one,rank_transpose,modes_rank] at h
  exact le_antisymm (rank_le_card_height _) h

/-- A polynomial on the cube with an explicit upper bound on its degree. -/
def Low (n d : ℕ) (f : Sign n → K) : Prop :=
  ∃ p : MvPolynomial (Fin (n-1)) K, p.totalDegree ≤ d ∧ ∀ s : Sign n, eval (bit K s) p = f s

omit [CharZero K] in
theorem kill {f : Sign n → K} {d : ℕ} (h : Low n d f)
    (t : Finset (Fin (n-1))) (ht : d + t.card + 2 ≤ n) :
    ∑ s : Sign n, chi K univ s * (chi K t s * f s) = 0 := by
  obtain ⟨p,hp,he⟩ := h
  have e := low_zero (n := n) (charPoly K t * p) (by
    have := (totalDegree_mul (charPoly K t) p).trans (Nat.add_le_add (charPoly_degree K t) hp)
    omega)
  simpa only [map_mul,eval_charPoly,he] using e

omit [CharZero K] in
theorem orthogonal (M : Sign n → Matrix J J K) (k l : J → ℕ)
    (h : ∀ i j, (∀ s, M s i j = 0) ∨
      k j + l i ≤ n ∧ Low n (n-k j-l i) (fun s => M s i j)) :
    (modes K n l)ᵀ * glue n M * modes K n k = 0 := by
  ext ⟨i,t⟩ ⟨j,u⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp only [dual_entry]
  simp only [modes,of_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Matrix.zero_apply]
  rcases h i j with hz|⟨hb,p,hp,he⟩
  · simp [hz]
  have hd := (totalDegree_mul p (charPoly K u.val)).trans
    (Nat.add_le_add hp (charPoly_degree K u.val))
  have hh := low_zero (n := n) (charPoly K t.val * (p * charPoly K u.val)) (by
    have := (totalDegree_mul (charPoly K t.val) _).trans (Nat.add_le_add (charPoly_degree K t.val) hd)
    have := t.property
    have := u.property
    omega)
  simpa only [map_mul,eval_charPoly,he,mul_assoc] using hh

end
end PermPaper4Barriers.Band
