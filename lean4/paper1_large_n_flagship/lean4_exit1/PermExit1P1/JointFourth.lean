module

public import PermExit1P1.RowSum

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



def jointCost (N : ℕ) (l : ℝ) := 16*exp 1*(√(√N)+√l)

theorem rowTotals (N : ℕ) (hl : 0 ≤ l) :
    ∑ j : Fin N, rowCost N (j.val+1) l ^ 4 ≤ jointCost N l ^ 4 := by
  have h := costSum N N l
  rw [← Fin.sum_univ_eq_sum_range] at h
  refine h.trans ?_
  rw [mul_assoc 64,Real.mul_self_sqrt (by positivity)]
  have hh : 4*l^2*(1-1/((N:ℝ)+1)) + 64*N ≤ 64*(√(√N)+√l)^4 := by
    have h1 : (√(√(N:ℝ)))^4 = N := by
      rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    have h2 : (√l)^4 = l^2 := by rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt hl]
    have h3 : (√(√(N:ℝ)))^4+(√l)^4 ≤ (√(√N)+√l)^4 := by
      rw [← sub_nonneg]
      ring_nf
      positivity
    have he : 1-1/((N:ℝ)+1) ≤ 1 := sub_le_self _ (by positivity)
    nlinarith only [sq_nonneg l,h1,h2,h3,mul_le_mul_of_nonneg_left he (sq_nonneg l)]
  exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (le_of_eq (by unfold jointCost;ring))

def fourNorm (x : Fin N → ℂ) := (∑ i, ‖x i‖^4)^((1:ℝ)/4)

theorem jointFourth (hl : 4 ≤ l) (M : Matrix (Fin N) (Fin N) ℂ) (hm : contractive M) :
    FinMoment l (jointCost N l) (fun e => fourNorm (M *ᵥ signsVector e)) := by
  have hf (j : Fin N) := heightMoment (by linarith : 2 ≤ l) M hm j
  have hh := momentMinkowski (show 1 ≤ l/4 by linarith)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin N → Bool)))
    (fun j e => height (M *ᵥ signsVector e) j ^ 4) (fun _ _ => by positivity)
    (fun j => rowCost N (j.val+1) l ^ 4) (fun _ => by positivity) (by
      intro j
      have hv (e) : 0 ≤ height (M *ᵥ signsVector e) j := norm_nonneg _
      simp only [← Real.rpow_natCast_mul (hv _),← Real.rpow_natCast_mul (hf j).1,
        Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
      exact (hf j).2.2)
  refine ⟨by unfold jointCost; positivity,fun _ => by unfold fourNorm;positivity,?_⟩
  have hc : 0 ≤ jointCost N l := by unfold jointCost; positivity
  have h0 (e) : 0 ≤ ∑ i, ‖(M *ᵥ signsVector e) i‖^4 := by positivity
  simp only [fourNorm,← Real.rpow_mul (h0 _),
    show 1/(4:ℝ)*l = l/4 by ring]
  simp only [heightSum] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
    (by positivity) (rowTotals N (by linarith : 0 ≤ l)) (by linarith : 0 ≤ l/4)).trans ?_)
    (Nat.cast_nonneg _))
  rw [← Real.rpow_natCast_mul hc,Nat.cast_ofNat,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]

end Perm86.P1
