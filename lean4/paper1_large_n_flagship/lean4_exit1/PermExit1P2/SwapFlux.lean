module

public import PermExit1P2.SwapDegrees

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

def volume (D : Finset (Flags n)) (f : Flags n → ℝ) := ∑ S ∈ D, f S

def step (f : Flags n → ℝ) (S T : Flags n) := if edge S T then |f S-f T| else 0

def flux (A B : Finset (Flags n)) (f : Flags n → ℝ) :=
  ∑ S ∈ A, ∑ T ∈ B, step f S T

theorem fluxPos (A B : Finset (Flags n)) (f : Flags n → ℝ) : 0 ≤ flux A B f := by
  exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ => by
    unfold step;split <;> simp)

theorem Full.cross (h : Full D U k l) (hi : i ∈ U) (f : Flags n → ℝ) :
    |volume (inside D i) f*l-volume (outside D i) f*k| ≤ flux (inside D i) (outside D i) f := by
  let A := inside D i
  let B := outside D i
  have u : volume A f*l = ∑ S ∈ A, ∑ T ∈ B, if edge S T then f S else 0 := by
    rw [volume,sum_mul]
    refine sum_congr rfl fun S a => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,h.missing hi a,mul_comm]
  have v : volume B f*k = ∑ S ∈ A, ∑ T ∈ B, if edge S T then f T else 0 := by
    rw [volume,sum_mul,sum_comm]
    refine sum_congr rfl fun T a => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul,h.present hi a,mul_comm]
  rw [u,v,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S _ => ?_)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun T _ => ?_)
  unfold step
  split <;> simp

theorem Full.splitCard (h : Full D U k l) (hi : i ∈ U) :
    ((inside D i).card:ℝ)+(outside D i).card=D.card ∧
    (inside D i).card*(l:ℝ)=(outside D i).card*(k:ℝ) := by
  have z := h.cross hi (fun _ => 1)
  have f : flux (inside D i) (outside D i) (fun _ => 1) = 0 := by simp [flux,step]
  rw [f] at z
  refine ⟨?_,?_⟩
  · exact_mod_cast card_filter_add_card_filter_not (s:=D) (p:=fun S => i ∈ S)
  · simpa [volume,sub_eq_zero] using z

theorem countPairs (D : Finset (Flags n)) (U : Flags n) (f : Flags n → ℝ)
    (P Q : Fin n → Flags n → Prop) [∀ i, DecidablePred (P i)] [∀ i, DecidablePred (Q i)] (d : ℕ)
    (h : ∀ S ∈ D, ∀ T ∈ D, edge S T →
        (U.filter (fun i => P i S ∧ Q i T)).card = d) :
    ∑ i ∈ U, flux (D.filter (P i)) (D.filter (Q i)) f = d*flux D D f := by
  have id (i : Fin n) (S : Flags n) :
      (if P i S then ∑ T ∈ D, if Q i T then step f S T else 0 else 0) =
        ∑ T ∈ D, if P i S ∧ Q i T then step f S T else 0 := by
    by_cases g : P i S <;> simp [g]
  simp only [flux,sum_filter,id,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S a => ?_
  rw [sum_comm]
  refine sum_congr rfl fun T b => ?_
  by_cases e : edge S T
  · have g := h S a T b e
    simp only [← sum_filter,sum_const,nsmul_eq_mul,g]
  simp [step,e]

