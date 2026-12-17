module

public import PermExit1P1.Swap

@[expose] public section

open Finset Matrix Module
noncomputable section
namespace Perm86.P1


variable {N s k K : ℕ}

def binary (f : ArrayAt N s) : Prop := ∀ S, f S = 0 ∨ f S = 1

def influence (f : ArrayAt N s) (i j : Fin N) :=
  (diff f i j ⬝ᵥ diff f i j)/(N.choose s:ℝ)

def average (f : ArrayAt N s) := (∑ S, f S)/(N.choose s:ℝ)

def exitRate (f : ArrayAt N s) :=
  (∑ i, ∑ j, influence f i j)/(4*s*((N:ℝ)-s))

def dirichlet (x : ArrayAt N s) := x ⬝ᵥ laplacian N s *ᵥ x

theorem influenceEvent {f : ArrayAt N s} (hf : binary f) (i j : Fin N) :
    influence f i j =
      ((univ.filter fun S => f S ≠ f (sw i j S)).card:ℝ)/(N.choose s:ℝ) := by
  unfold influence dotProduct diff
  rw [← sum_boole]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  rcases hf S with h|h <;> rcases hf (sw i j S) with he|he <;> norm_num [h,he]

theorem exitIdentity (f : ArrayAt N s) (hs : s < N) (h : 0 < s) :
    dirichlet f = exitRate f * s * ((N:ℝ)-s) * N.choose s := by
  have hc : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos hs.le
  have he : (s:ℝ) < N := by exact_mod_cast hs
  simp only [exitRate,influence,div_eq_mul_inv,← Finset.sum_mul,swapEnergy hs,dirichlet]
  have : 0 < (N:ℝ)-s := sub_pos.mpr he
  field_simp

theorem dirichletPos (hs : s < N) (f : ArrayAt N s) : 0 ≤ dirichlet f := by
  have he := swapEnergy hs f f
  have h : 0 ≤ ∑ i, ∑ j, diff f i j ⬝ᵥ diff f i j :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  unfold dirichlet
  linarith

theorem smallPair {f : ArrayAt N s} (hf : binary f) (g : ArrayAt N s)
    (i j : Fin N) {H ε : ℝ} (hh : 0 < H) (he : 0 < ε)
    (hi : influence f i j ≤ (ε/H)^2)
    (hb : sizeFour (diff g i j) ≤ H * (diff g i j ⬝ᵥ diff g i j))
    (hs : s ≤ N) :
    2*(diff f i j ⬝ᵥ diff g i j) ≤
      ε*(diff f i j ⬝ᵥ diff f i j) + (diff g i j ⬝ᵥ diff g i j) := by
  let a := diff f i j
  let b := diff g i j
  have ha : fourth a = a ⬝ᵥ a := by
    refine sum_congr rfl fun S _ => ?_
    unfold a diff
    rcases hf S with h|h <;> rcases hf (sw i j S) with h'|h' <;> norm_num [h,h']
  have hc : (0:ℝ) < N.choose s := by exact_mod_cast Nat.choose_pos hs
  have h1 : sizeFour a * H ≤ ε * N.choose s := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sizeFourSq,ha,mul_pow]
    change (a ⬝ᵥ a) / (N.choose s:ℝ) ≤ _ at hi
    field_simp at hi ⊢
    linarith
  have h2 : ∑ S, a S ^ 2 * b S ^ 2 ≤ ε * (b ⬝ᵥ b) := by
    apply le_of_mul_le_mul_left _ hc
    have hn : 0 ≤ b ⬝ᵥ b := sum_nonneg fun _ _ => mul_self_nonneg _
    calc
      _ ≤ sizeFour a * sizeFour b := crossFourth a b
      _ ≤ sizeFour a * (H * (b ⬝ᵥ b)) := mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_right h1 hn).trans_eq (by ring)
  have h3 : 2*ε*(a ⬝ᵥ b) ≤ ε^2*(a ⬝ᵥ a) + ∑ S, a S^2*b S^2 := by
    unfold dotProduct
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    unfold a diff
    rcases hf S with h|h <;> rcases hf (sw i j S) with h'|h' <;>
      rw [h,h'] <;> nlinarith [sq_nonneg (ε+b S),sq_nonneg (ε-b S)]
  change 2*(a ⬝ᵥ b) ≤ ε*(a ⬝ᵥ a) + b ⬝ᵥ b
  apply le_of_mul_le_mul_left _ he
  linarith

theorem lowEnergy {f : ArrayAt N s} (hf : binary f) (hs : s < N)
    (h1 : N ≤ 3*s) (h2 : 3*s ≤ 2*N) (hn : 6*K ≤ N) {ε : ℝ} (he : 0 < ε)
    (hi : ∀ i j, influence f i j ≤ (ε/(1+360*(K:ℝ))^K)^2)
    (hk : k ≤ K) {y : ArrayAt N s} (hy : y ∈ block N s k) (hp : f ⬝ᵥ y = y ⬝ᵥ y) :
    dirichlet y ≤ ε*dirichlet f := by
  have hb i j := (blockFourth K hk hn h1 h2 _ (diffBlock hy i j)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hk)
      (sum_nonneg fun _ _ => mul_self_nonneg _))
  have h := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => smallPair hf y i j (by positivity) he (hi i j) (hb i j) hs.le))
  simp only [sum_add_distrib,← Finset.mul_sum,swapEnergy hs] at h
  have e := blockEigen (by omega : k ≤ s) (by omega : k+s ≤ N) hy
  unfold dirichlet
  rw [e,dotProduct_smul,smul_eq_mul,hp,dotProduct_smul,smul_eq_mul] at h
  rw [e,dotProduct_smul,smul_eq_mul]
  linarith

end Perm86.P1
