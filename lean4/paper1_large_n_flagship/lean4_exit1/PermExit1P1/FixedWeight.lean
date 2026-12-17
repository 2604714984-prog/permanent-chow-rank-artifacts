module

public import PermExit1P1.Jensen

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


def signLp {N : ℕ} (l : ℝ) (f : Signs N → ℂ) := (∑ e, atom N * ‖f e‖^l)^(1/l)

theorem fixedWeight {N q : ℕ} (hn : 0 < N) (hq : q ≤ N) {l : ℝ} (hl : 2 ≤ l)
    (f : Signs N → ℂ) :
    let p := (q:ℝ)/N
    (∀ e : Signs N, (frame p e).PosSemidef) ∧
    (∑ e : Signs N, effect p e) = 1 ∧
    (∀ e : Signs N, (layerTrace q (frame p e)).re ≤ (N:ℝ)+1) ∧
    (∀ r : Fin N → Letter,
      representation (effect p) (fun e => ∏ i, recover (r i) (e i)) = letterTensor p r) ∧
    schatten l (representation (restrictFrame q p) f) ≤ ((N:ℝ)+1)^(1/l)*signLp l f ∧
    schatten l (representation (restrictFrame q p) f) ≤ 2*((N:ℝ)+1)^(1/l)*signLp l f := by
  intro p
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by unfold p; positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hq)⟩
  have he : (N:ℝ)*p = q := mul_div_cancel₀ _ (by positivity)
  refine ⟨framePositive hp,frameMean p N,frameTrace hq hp he,recoverDistinct p,?_⟩
  have ht := jensenTrace (restrictFrame q p) f (restrictPositive hp)
    (restrictedMean N q p) hl
  have hN : (0:ℝ) < N.choose q := by exact_mod_cast Nat.choose_pos hq
  have hl' : 0 < l := by linarith
  have ha : 0 ≤ atom N := by unfold atom; positivity
  have h : schatten l (representation (restrictFrame q p) f) ≤ ((N:ℝ)+1)^(1/l)*signLp l f := by
    unfold schatten signLp
    rw [sliceCard, ← Real.mul_rpow (by positivity) (sum_nonneg fun _ _ => by positivity)]
    apply Real.rpow_le_rpow _ _ (by positivity)
    · exact div_nonneg (sum_nonneg fun i _ => Real.rpow_nonneg
        ((posSemidef_conjTranspose_mul_self _).eigenvalues_nonneg i) _) hN.le
    rw [div_le_iff₀ hN, mul_sum, sum_mul]
    refine ht.trans (sum_le_sum fun e _ => ?_)
    exact (mul_le_mul_of_nonneg_right (restrictedTrace hq hp he e)
      (Real.rpow_nonneg (norm_nonneg (f e)) l)).trans (le_of_eq (by ring))
  refine ⟨h,h.trans ?_⟩
  rw [mul_assoc]
  have hpos : 0 ≤ ((N:ℝ)+1)^(1/l) * signLp l f := by
    unfold signLp
    positivity
  exact le_mul_of_one_le_left hpos (by norm_num)

end Perm86.P1
