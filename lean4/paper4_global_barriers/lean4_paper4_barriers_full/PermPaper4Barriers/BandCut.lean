module
public import PermPaper4Barriers.BandModes

open Finset Matrix MvPolynomial
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {K A B J : Type} [Field K] [Fintype A] [Fintype J] [DecidableEq J] {n a : ℕ}

def signed (n : ℕ) (H : Sign n → Matrix B A K) := ∑ s : Sign n, chi K univ s • H s

def output (n : ℕ) (Y : Sign n → Matrix B J K) : Matrix B (J × Sign n) K :=
  Matrix.of fun b p => chi K univ p.2 * Y p.2 b p.1

def input (n : ℕ) (M : Sign n → Matrix J J K) (X : Sign n → Matrix J A K) :
    Matrix (J × Sign n) A K :=
  Matrix.of fun p a => ((M p.2)⁻¹ * X p.2) p.1 a

omit [Fintype A] in
theorem factor (Y : Sign n → Matrix B J K) (M : Sign n → Matrix J J K)
    (X : Sign n → Matrix J A K) :
    signed n (fun s => Y s * (M s)⁻¹ * X s) = output n Y * input n M X := by
  ext b a
  rw [signed,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp only [output,input,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
  apply sum_congr rfl
  intro s _
  rw [Matrix.mul_apply,mul_sum]
  simp only [mul_assoc]

omit [Fintype A] in
theorem column_loss (Y : Sign n → Matrix B J K) (k : J → ℕ)
    (h : ∀ b j, k j ≤ n ∧ Low n (n-k j) (fun s => Y s b j)) :
    output n Y * modes K n k = 0 := by
  ext b ⟨j,t⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right]
  simp only [output,modes,of_apply,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,Matrix.zero_apply]
  obtain ⟨hj,he⟩ := h b j
  simpa only [mul_assoc,mul_comm,mul_left_comm] using
    kill he t.val (by have := t.property; omega)

omit [Fintype A] in
theorem row_loss (X : Sign n → Matrix J A K) (M : Sign n → Matrix J J K) (l : J → ℕ)
    (hm : ∀ s, (M s).det ≠ 0)
    (h : ∀ j a, l j ≤ n ∧ Low n (n-l j) (fun s => X s j a)) :
    (modes K n l)ᵀ * glue n M * input n M X = 0 := by
  ext ⟨j,t⟩ a
  rw [Matrix.mul_apply,Fintype.sum_prod_type_right,Matrix.zero_apply]
  obtain ⟨hj,he⟩ := h j a
  refine Eq.trans ?_ (kill he t.val (by have := t.property; omega))
  apply sum_congr rfl
  intro s _
  simp only [dual_entry,input,of_apply,mul_assoc,← mul_sum]
  change _ * (_ * (M s * ((M s)⁻¹ * X s)) j a) = _
  rw [← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hm s)),Matrix.one_mul]

variable [CharZero K]

theorem two_sided (hn : 1 ≤ n) (Y : Sign n → Matrix B J K)
    (M : Sign n → Matrix J J K) (X : Sign n → Matrix J A K) (k l : J → ℕ)
    (hm : ∀ s, (M s).det ≠ 0)
    (hy : ∀ b j, k j ≤ n ∧ Low n (n-k j) (fun s => Y s b j))
    (hx : ∀ j a, l j ≤ n ∧ Low n (n-l j) (fun s => X s j a))
    (hc : ∀ i j, (∀ s, M s i j = 0) ∨ k j + l i ≤ n ∧ Low n (n-k j-l i) (fun s => M s i j)) :
    (signed n (fun s => Y s * (M s)⁻¹ * X s)).rank +
      (∑ j, loss n (k j)) + (∑ j, loss n (l j)) ≤ 2^(n-1) * Fintype.card J := by
  rw [factor]
  have h := double_loss _ _ _ _ (column_loss Y k hy) (row_loss X M l hm hx)
    (orthogonal M k l hc) (modes_rank K n k) (dual_rank M l hm)
  simpa only [Mode,Fintype.card_sigma,short_card _ _ hn,Fintype.card_prod,Sign,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,mul_comm] using h

theorem band_cut (hn : 1 ≤ n) (ha : a ≤ n) (Y : Sign n → Matrix B J K)
    (M : Sign n → Matrix J J K) (X : Sign n → Matrix J A K) (k l : J → ℕ)
    (hm : ∀ s, (M s).det ≠ 0)
    (hy : ∀ b j, k j ≤ n ∧ Low n (n-k j) (fun s => Y s b j))
    (hx : ∀ j a, l j ≤ n ∧ Low n (n-l j) (fun s => X s j a))
    (hc : ∀ i j, (∀ s, M s i j = 0) ∨ n ≤ k j + l i + a ∧
      k j + l i ≤ n ∧ Low n (n-k j-l i) (fun s => M s i j)) :
    (signed n (fun s => Y s * (M s)⁻¹ * X s)).rank ≤ U n a * Fintype.card J := by
  have h := two_sided hn Y M X k l hm hy hx (fun i j => (hc i j).imp_right And.right)
  obtain ⟨π,hπ⟩ := matching (hm (fun _ => false))
  have e := sum_le_sum (s := univ) (fun j _ =>
    matched (k := k j) (l := l (π j)) hn ha
      (((hc (π j) j).resolve_left (fun z => hπ j (z _))).1))
  rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp π (fun j => loss n (l j)),
    sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,mul_comm (Fintype.card J),
    mul_comm (Fintype.card J)] at e
  omega

end
end PermPaper4Barriers.Band
