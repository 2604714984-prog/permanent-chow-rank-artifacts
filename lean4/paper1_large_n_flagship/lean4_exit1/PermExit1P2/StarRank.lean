module

public import PermExit1P2.StarBound
public import PermExit1P2.NodeCosts

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

variable {a : ℝ} {X : Space K n 1} {Z : Space K n (s+1)} {v : Cursor K n s} {d : ℕ}


theorem extraBound (hr : r.toFinset=univ) (Y : Space K n s) (i : Fin n) (hs : s ≤ n) :
    extra r Y i ≤ normalizedMix Y i * n.choose s := by
  have k : dim (purePresent Y i) ≤ incidence r Y i := by
    rw [← mass r (R:=∅) (P:=∅) (Y:=purePresent Y i) (by intro _ _ _ _;simp) (by simp [hr])]
    refine sum_le_sum fun S _ => ?_
    split
    · exact markOrder (leadMono (show purePresent Y i ≤ Y from inf_le_left))
    next a =>
      apply (markZero ?_).le
      intro l
      have e := pieceBit (leadMono (presentSub Y i) l)
      simp [bit,a] at e
  have h := Nat.choose_pos hs
  rw [extra,normalizedMix,div_mul_cancel₀ _ (by positivity)]
  linarith only [k,pureRank Y i,pieceSplit Y i]

theorem incidentBound (hr : r.toFinset=univ) (Y : Space K n s) (i : Fin n)
    (lo : 0 < s) (hi : s < n) :
    n*incidence r Y i - s*Swap.volume (Swap.all n s) (mark r Y) ≤
      n*(n.choose s:ℝ)*max (nodeYes Y i-nodeNo Y i) 0 := by
  let θ := (s:ℝ)/n
  have p : 0 < n := by omega
  have q := Nat.choose_pos hi.le
  have w : 0 ≤ θ := by unfold θ;positivity
  have u : θ ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hi.le)
  have g := mul_le_mul_of_nonneg_left (le_max_left (nodeYes Y i-nodeNo Y i) 0)
    (mul_nonneg w (sub_nonneg.mpr u))
  rw [show θ*(1-θ)*(nodeYes Y i-nodeNo Y i) = projectionPotential Y i from
    (projectionFormula Y i lo hi).symm] at g
  have t := g.trans (mul_le_of_le_one_left (le_max_right _ _) (by nlinarith))
  unfold projectionPotential density at t
  have k := extraPos (Y:=Y) (R:=∅) (P:=∅) (by intro _ _ _ _;simp)
    (r:=r) (by simp [hr]) i
  unfold extra at k
  rw [mass r (R:=∅) (P:=∅) (by intro _ _ _ _;simp) (by simp [hr])]
  field_simp at t
  linarith only [t,mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α:=ℝ) n)]

theorem discrepancy (hr : r.toFinset=univ) (Y : Space K n s) (Z : Space K n (s+1))
    (i : Fin n) (lo : 0 < s) (hi : s < n)
    {D B : ℝ} (hD : misses r Y Z i ≤ n.choose s*D)
    (hB : Swap.backward n s (mark r Y) (mark r Z) ≤ B) (bp : 0 ≤ B) :
    ∑ j, Swap.changeCount s (mark r Y) i j ≤
      n*(n.choose s:ℝ)*(4*D+4*B+2*max (nodeYes Y i-nodeNo Y i) 0) := by
  have w := incidentBound hr Y i lo hi
  have b : 0 < Swap.edges n s := by
    have := Nat.choose_pos hi.le
    have := Nat.sub_pos_of_lt hi
    unfold Swap.edges;positivity
  have e := (div_le_iff₀ b).mp hB
  have g : 0 ≤ misses r Y Z i := sum_nonneg (fun _ _ => by split <;> positivity)
  have d := mul_le_mul (show (s:ℝ) ≤ n by exact_mod_cast hi.le) hD g (by positivity)
  have h := mul_le_mul_of_nonneg_left
    (show Swap.edges n s ≤ n*(n.choose s:ℝ) by
      rw [Swap.edges,mul_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n s) (by positivity)) bp
  apply (Swap.starBound s i (mark r Y) (mark r Z) hi.le).trans
  unfold misses at d
  unfold incidence at w
  linarith only [w,e,h,d]

