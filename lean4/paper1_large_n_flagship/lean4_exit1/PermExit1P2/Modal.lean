module

public import PermExit1P2.HeadSample

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

def binTerm (n : ℕ) (p : ℝ) (i : ℕ) := (n.choose i:ℝ)*p^i*(1-p)^(n-i)

theorem binStep (i : ℕ) (hi : i < n) (p : ℝ) :
    binTerm n p (i+1)*((i:ℝ)+1)*(1-p) = binTerm n p i*((n:ℝ)-i)*p := by
  have h := Nat.choose_mul_succ_eq (n-1) i
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have a : (n.choose (i+1):ℝ)*((i:ℝ)+1) = n.choose i*((n:ℝ)-i) := by
    rw [← pinDen n i (by omega),mul_comm,← Nat.cast_sub hi.le]
    exact_mod_cast h
  unfold binTerm
  rw [pow_succ,show n-i=n-(i+1)+1 by omega,pow_succ (1-p)]
  linarith only [congrArg (fun x => x * p^i * p * (1-p)^(n-(i+1)) * (1-p)) a]

theorem binMode {j : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p < 1)
    (hj : j ≤ n) (eq : n*p=(j:ℝ)) (i : ℕ) (hi : i ≤ n) :
    binTerm n p i ≤ binTerm n p j := by
  have d : ∀ l : ℕ, 0 ≤ binTerm n p l := fun l => by
    have h := sub_nonneg.mpr hq.le
    unfold binTerm
    positivity
  have a : ∀ l : ℕ, l < n →
      binTerm n p (l+1)*(((l:ℝ)+1)*(1-p)) =
        binTerm n p l*(((n:ℝ)-l)*p) := fun l h => by
    simpa only [mul_assoc] using binStep l h p
  rcases le_total i j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      have e : (↑(l+1:ℕ):ℝ) = (l:ℝ)+1 := by push_cast;rfl
      rw [e] at eq
      have inc : ∀ t : ℕ, t < l+1 → binTerm n p t ≤ binTerm n p (t+1) := by
        intro t ht
        have ht' : (t:ℝ) ≤ l := by exact_mod_cast (show t ≤ l by omega)
        apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < (t:ℝ)+1) (sub_pos.mpr hq))
        rw [a t (by omega)]
        exact mul_le_mul_of_nonneg_left (by linarith) (d t)
      clear ih
      have chain : ∀ t, i ≤ t → t ≤ l+1 → binTerm n p i ≤ binTerm n p t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact fun _ => le_rfl
        | succ t _ ih => exact fun w => (ih (by omega)).trans (inc t w)
      exact chain _ (by omega) le_rfl
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ l h ih =>
      apply le_trans _ (ih (by omega))
      have hl : (j:ℝ) ≤ l := by exact_mod_cast h
      apply le_of_mul_le_mul_right _ (mul_pos (by positivity : 0 < (l:ℝ)+1) (sub_pos.mpr hq))
      rw [a l hi]
      exact mul_le_mul_of_nonneg_left (by linarith) (d l)

theorem modalMass {j : ℕ} {p : ℝ} (hp : 0 ≤ p) (hq : p < 1)
    (hj : j ≤ n) (eq : n*p=(j:ℝ)) :
    1 ≤ ((n:ℝ)+1)*binTerm n p j := by
  let S : Finset (Fin n) := univ
  have he : S.card = n := by simp [S]
  have a := bernConst S p 1
  rw [bernLayers,he] at a
  calc
    _ = _ := a.symm
    _ ≤ ∑ _i ∈ range (n+1), binTerm n p j := by
      apply sum_le_sum
      intro i hi
      have h := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [fixedUnit S i (by omega),mul_one]
      exact binMode hp hq hj eq i h
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_range];push_cast;rfl
