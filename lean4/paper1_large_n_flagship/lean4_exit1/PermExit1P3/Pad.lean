module

public import PermExit1P3.Rate
public import PermExit1P3.Strict

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Finset

theorem padded {m i n j : ℕ} (hi : i ≤ j) (hj : j-i ≤ n-m) (hm : m ≤ n) :
    layer m i ≤ layer n j := by
  have h : 1 ≤ (n-m).choose (j-i) := Nat.choose_pos hj
  have e := (Nat.mul_le_mul_left (m.choose i) h).trans (chooseBlock m (n-m) i (j-i))
  rw [mul_one,Nat.add_sub_of_le hi,Nat.add_sub_of_le hm] at e
  unfold layer; exact_mod_cast e

theorem centralLower (n : ℕ) :
    (2:ℝ)^n ≤ ((n:ℝ)+1)*Book.d n := by
  have a := sum_le_sum (s:=range (n+1)) (fun j _ => Nat.choose_le_middle j n)
  rw [Nat.sum_range_choose,sum_const,card_range,smul_eq_mul] at a
  unfold Book.d center
  exact_mod_cast a

variable {n : ℕ}

theorem Tall.strong (h : Tall n) : 10000*log n ≤ √n ∧ 1000000*√n ≤ (n:ℝ) := by
  have p := h.pos
  have hp : (0:ℝ) < n := by linarith
  have l := h.largeLog
  have a := logPower n hp l
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ 5*log n) a 2
  rw [sq ((n:ℝ)^(3/40:ℝ)),← rpow_add hp] at b
  have c : (n:ℝ)^((3:ℝ)/40+3/40) ≤ √n := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le p.le (by norm_num)
  have k : (1000000:ℝ) ≤ √n := (Real.le_sqrt (by norm_num) hp.le).mpr (by exact_mod_cast h.large)
  exact ⟨by nlinarith, by nlinarith [Real.sq_sqrt hp.le]⟩

theorem Tall.plus (h : Tall n) : log ((n:ℝ)+1) ≤ log n+1 := by
  have p := h.pos
  have h1 := log_le_log (by positivity) (show (n:ℝ)+1 ≤ n*2 by linarith)
  rw [log_mul (by linarith) (by norm_num)] at h1
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem Tall.paddedLog (h : Tall n) :
    let k := (↑(n/1000:ℕ):ℝ)
    k*slope 1000-(log n+1) ≤ log (layer n (cut n)) ∧
    log (layer n (cut n)) ≤ (k+1)*slope 1000 ∧
    log (midCount n) ≤ (k+1)*slope 952 := by
  have hn := h.large
  let k := n/1000
  have a : layer (1000*k) (390*k) ≤ layer n (cut n) := by
    unfold cut k; apply padded <;> omega
  have b : layer n (cut n) ≤ layer (1000*(k+1)) (390*(k+1)) := by
    unfold cut k; apply padded <;> omega
  have c : midCount n ≤ layer (952*(k+1)) (390*(k+1)) := by
    change layer (midWidth n+cut n-1) (cut n) ≤ _
    unfold midWidth cut k; apply padded <;> omega
  have pos := Book.layerPos (by omega : 390*k ≤ 1000*k)
  have m : 0 < midCount n := Book.layerPos
    (show cut n ≤ midWidth n+cut n-1 by unfold midWidth; omega)
  have a' := (blockLog 1000 k (by decide)).1.trans (log_le_log pos a)
  have s : (1000:ℝ)*k ≤ n := by exact_mod_cast (by unfold k; omega : 1000*k ≤ n)
  have u := (log_le_log (by positivity) (add_le_add_left s 1)).trans h.plus
  have b' := (log_le_log (pos.trans_le a) b).trans (blockLog 1000 (k+1) (by decide)).2
  have c' := (log_le_log m c).trans (blockLog 952 (k+1) (by decide)).2
  push_cast at a' b' c'
  exact ⟨by change (k:ℝ)*_ - _ ≤ _; linarith,b',c'⟩

end PermExit1P3
