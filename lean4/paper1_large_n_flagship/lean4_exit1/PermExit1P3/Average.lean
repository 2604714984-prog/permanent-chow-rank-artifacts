module

public import PermExit1P3.Roots

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
variable {n p l : ℕ}

theorem ratioBoards (s : BoardScale n p l) (u : ℕ) (hu : u ≤ Nat.sqrt n + 1) :
    n.choose u ≤ 3^u*(n-p).choose u := by
  induction u with
  | zero => simp
  | succ u ih =>
    have h := ih (by omega)
    have k := (s.hit u hu).1
    apply le_of_mul_le_mul_right _ (Nat.succ_pos u)
    rw [Nat.choose_succ_right_eq,mul_assoc, Nat.choose_succ_right_eq,pow_succ]
    calc
      _ ≤ (3^u*(n-p).choose u)*(3*(n-p-u)) := Nat.mul_le_mul h k
      _ = _ := by ring

structure BoardRead (n p : ℕ) (R J err : ℝ) where
  ranks : Fin (n.choose (Nat.sqrt n+1)^2) → ℝ
  oneBoard : ∀ i, ranks i ≤ ((Nat.sqrt n+1:ℕ):ℝ)^2*J*(n:ℝ)^2*err
  average : R*((n-p).choose (Nat.sqrt n+1):ℝ)^2 ≤ ∑ i, ranks i

theorem boardEstimate (s : BoardScale n p l) {R J err : ℝ}
    (a : BoardRead n p R J err) (hp : 0 ≤ J) (he : 0 ≤ err) :
    R ≤ (9:ℝ)^(Nat.sqrt n+1)*((Nat.sqrt n+1:ℕ):ℝ)^2*J*(n:ℝ)^2*err := by
  let b := Nat.sqrt n+1
  let Y := (b:ℝ)^2*J*(n:ℝ)^2*err
  have y0 : 0 ≤ Y := by unfold Y; positivity
  have pos : 0 < (n-p).choose b := Nat.choose_pos s.board.2.2
  have h : (n.choose b:ℝ) ≤ (3:ℝ)^b*(n-p).choose b := by
    exact_mod_cast ratioBoards s b le_rfl
  have z := sum_le_sum (s:=univ) (fun i _ => a.oneBoard i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow] at z
  have t := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) y0
  rw [mul_pow,← pow_mul,mul_comm b 2,pow_mul,show (3:ℝ)^2=9 by norm_num] at t
  have k := (a.average.trans z).trans t
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < ((n-p).choose b:ℝ)^2)
  apply k.trans
  unfold Y b
  exact le_of_eq (by ring)

end PermExit1P3
