module

public import PermExit1P2.GApplication
public import PermExit1P3C.NumericT

@[expose] public section
noncomputable section
namespace Perm86.Merge
open Perm86.P2 Perm86.P2.Ground
universe u
variable {n : ℕ}

def big := (chosen start.{u} le_rfl).coarse.caps.big

theorem big_eq (hn : start.{u} ≤ n) :
    big.{u} = (chosen n hn).coarse.caps.big := by
  unfold big LocalNumeric.coarse
  exact congrArg CoarseCaps.big ((plan.{u}.end.base.three.uniformCoarse rfl _ _ _ _).1)

theorem headPrice (hn : start.{u} ≤ n) :
    (PermExit1P3C.uRad n : ℝ)*big.{u}*Real.log n/n ≤ (n:ℝ)^(-(1:ℝ)/8)/2 := by
  rw [big_eq hn]
  apply coarseAbsorb (chosen n hn) le_rfl
  have hp : (1:ℝ) ≤ n := by
    have : 16 ≤ n := (le_max_left _ _).trans hn
    exact_mod_cast (show 1 ≤ n by omega)
  have h := Real.one_le_rpow hp (by norm_num : (0:ℝ) ≤ 3/4)
  unfold PermExit1P3C.uRad power
  have hc := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 4 * (n:ℝ)^(3/4:ℝ))
  linarith

def actualPlan : PermExit1P3C.UpstreamNumericPlan where
  N0 := start.{u}
  hN0 := (show 3 ≤ 16 by decide).trans (le_max_left _ _)
  c0 := plan.{u}.c₀
  hc0 := (plan.{u}.end.base.uniform _ le_rfl).2.1
  C_big := big.{u}
  hC_big := (chosen start.{u} le_rfl).coarse.trace.2.2.1.le
  remainder := plan.{u}.remainder
  at_large n hn := {
    large := hn
    margin := (chosen n hn).margin
    room := (chosen n hn).room
    coarse_absorb := headPrice hn
    reflection := by
      intro s hs ha
      rw [show n-s-2 = n-(s+2) by omega,Nat.cast_sub hs,Nat.cast_add,Nat.cast_ofNat,
        ← sub_sub]
      exact (chosen n hn).reflection s hs ha }

end Perm86.Merge

namespace Perm86.TopLevel
open Perm86.Merge PermExit1P3C
universe u
def N_T := Classical.choose (eventuallyT actualPlan.{u})

theorem N_T_spec : 3 ≤ N_T.{u} ∧ ∀ n ≥ N_T.{u}, NumericT actualPlan.{u} n :=
  Classical.choose_spec (eventuallyT actualPlan.{u})

end Perm86.TopLevel
