module

public import PermExit1P2.StarSym

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap
variable {m s : ℕ} {S : Flags m} {i j v : Fin m}

def out (s : ℕ) (i : Fin m) (F : Flags m → Fin m → ℝ) :=
  ∑ j, ∑ S ∈ all m s, if i ∉ S ∧ j ∈ S then F S j else 0

def incoming (s : ℕ) (i : Fin m) (F : Flags m → Fin m → ℝ) :=
  ∑ j, ∑ S ∈ all m s, if i ∈ S ∧ j ∉ S then F S j else 0

theorem outDual (s : ℕ) (i : Fin m) (F : Flags m → Fin m → ℝ) :
    out s i (fun S j => F (exchange i j S) j) = incoming s i F := by
  unfold out incoming
  refine sum_congr rfl fun j _ => ?_
  rw [← flipSum i j s (fun S => if i ∈ S ∧ j ∉ S then F S j else 0)]
  simp [memFlip,and_comm]

theorem outCount (s : ℕ) (i : Fin m) (F : Flags m → ℝ) :
    out s i (fun S _ => F S) = s * ∑ S ∈ all m s, if i ∈ S then 0 else F S := by
  unfold out
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S h => ?_
  by_cases e : i ∈ S
  · simp [e]
  simp only [e,not_false_eq_true,true_and,ite_false,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,nsmul_eq_mul,memAll.mp h]

theorem inCount (s : ℕ) (i : Fin m) (F : Flags m → ℝ) :
    incoming s i (fun S _ => F S) = (↑(m-s:ℕ):ℝ) * ∑ S ∈ all m s, if i ∈ S then F S else 0 := by
  unfold incoming
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun S h => ?_
  by_cases e : i ∈ S
  · rw [ite_eq_left e,← sum_filter,show univ.filter (fun j => i ∈ S ∧ j ∉ S) = Sᶜ by
      ext;simp [e],sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,memAll.mp h]
  simp [e]

theorem eachWay (s : ℕ) (f : Flags m → ℝ) (i : Fin m) :
    ∑ j, changeCount s f i j =
      2*out s i (fun S j => |f S-f (exchange i j S)|) := by
  let F := fun S j => |f S-f (exchange i j S)|
  have g : out s i F = incoming s i F := by
    rw [← outDual]
    congr 1
    funext S j
    unfold F
    rw [flipTwice,abs_sub_comm]
  change _ = 2*out s i F
  rw [two_mul,show out s i F+out s i F = out s i F+incoming s i F by rw [g]]
  unfold out incoming changeCount
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : i ∈ S ↔ j ∈ S
  · simp [F,flipSame h,h]
  by_cases a : i ∈ S
  · have b : j ∉ S := by tauto
    simp [F,a,b]
  have b : j ∈ S := by tauto
  simp [F,a,b]

theorem starLower (f : Flags m → ℝ) (hs : s ≤ m) {c : ℝ} (z : i ≠ j)
    (h : c ≤ influence s f i j) :
    ∃ k, c*m*m.choose s ≤ 3*∑ v, changeCount s f k v := by
  have u := Nat.choose_pos hs
  have q := (le_div_iff₀ (by positivity : 0 < (m.choose s:ℝ))).mp h
  have g := sum_le_sum (s:=univ) fun v _ => byThird s f i j v z
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum] at g
  have y := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) m)
  rcases le_total (∑ v, changeCount s f i v) (∑ v, changeCount s f j v) with a|a
  · exact ⟨j,by linarith⟩
  exact ⟨i,by linarith⟩

