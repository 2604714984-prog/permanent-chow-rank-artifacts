module

public import PermExit1P2.OpeningChain
public import PermExit1P2.FinalQuad

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

def seen (H : Flags n) (k : ℕ) (i : Fin n) : ℝ :=
  if ∃ F ⊆ H, i ∈ F ∧ number F = k then 1 else 0

def size (H : Flags n) (k : ℕ) : ℝ := ∑ i ∈ H, seen H k i

theorem sizeRange (H : Flags n) (k : ℕ) : size H k ∈ Set.Icc (0:ℝ) H.card := by
  unfold size
  constructor
  · apply sum_nonneg
    intro i _
    unfold seen
    split <;> norm_num
  rw [← show ∑ _i ∈ H, (1:ℝ) = H.card by simp]
  apply sum_le_sum
  intro i _
  unfold seen
  split <;> norm_num

theorem counted {F H : Flags n} (p : F ⊆ H) : size H (number F) = F.card := by
  have a : ∀ i, seen H (number F) i = if i ∈ F then 1 else 0 := by
    intro i
    unfold seen
    split
    · next h =>
      obtain ⟨G,_,e,f⟩ := h
      rw [numberInj f] at e
      simp [e]
    next h => exact (ite_eq_right (fun g => h ⟨_,p,g,rfl⟩)).symm
  unfold size
  simp only [a,← sum_filter]
  rw [show H.filter (· ∈ F) = F by ext i; simp only [mem_filter];exact and_iff_right_of_imp (@p i)]
  simp

variable (H : Flags n) (V : Space K n s) (D : ℝ)
def weight (k : ℕ) := dim (part H V k)/D

theorem sumWeight : ∑ k ∈ range (timeEnd n), weight H V D k = dim V/D := by
  simp only [weight,div_eq_mul_inv,← sum_mul,Quad.mass]

theorem firstMoment (hd : 0 ≤ D) (θ : ℝ) :
    ∑ i ∈ H, (dim (purePresent V i)/D-θ*(dim V/D)) ≤
      ∑ k ∈ range (timeEnd n), weight H V D k*(size H k-H.card*θ) := by
  have p (i : Fin n) (hi : i ∈ H) : dim (purePresent V i)/D ≤
      ∑ k ∈ range (timeEnd n), weight H V D k*seen H k i := by
    apply le_trans (div_le_div_of_nonneg_right (hasMass H V i hi) hd)
    rw [div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro k _
    unfold weight seen
    split <;> simp [div_eq_mul_inv]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  simp only [size,mul_sub,sum_sub_distrib,← sum_mul,sumWeight,Finset.mul_sum]
  rw [sum_comm]
  exact sub_le_sub (sum_le_sum p) (by ring_nf;exact le_rfl)
