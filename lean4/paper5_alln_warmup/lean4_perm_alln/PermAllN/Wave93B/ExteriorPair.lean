module
public import PermAllN.Wave93B.KPlus

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {i j : Fin n}
def toggle (i : Fin n) (S : Face n) := if i ∈ S then S.erase i else insert i S

theorem flip_self (i : Fin n) (S : Face n) : toggle i (toggle i S) = S := by
  by_cases h : i ∈ S
  · simp [toggle,h]
  simp [toggle,h]

theorem flip_pair (h : i≠j) (S : Face n) : toggle j (toggle i S) = toggle i (toggle j S) := by
  ext k
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
    simp [toggle,h,Ne.symm h,hi,hj] <;> grind

variable (K : Type*) [Field K]
def phase (i : Fin n) (S : Face n) : K := (-1)^((S.filter (· < i)).card)

theorem phase_step (S : Face n) (h : j < i) (hj : j ∉ S) :
    phase K i (insert j S) = -phase K i S := by
  rw [phase,filter_insert,ite_eq_left h,card_insert_of_notMem (by simp [hj]),pow_succ]
  simp [phase]

theorem phase_flip (i j : Fin n) (S : Face n) : phase K i (toggle j S) =
    if j < i then -phase K i S else phase K i S := by
  by_cases h : j < i
  · rw [ite_eq_left h]
    by_cases he : j ∈ S
    · have hh := phase_step K (S.erase j) h (notMem_erase _ _)
      rw [insert_erase he] at hh
      rw [toggle,ite_eq_left he,hh,neg_neg]
    rw [toggle,ite_eq_right he,phase_step K S h he]
  rw [ite_eq_right h,phase,phase,show (toggle j S).filter (· < i) = S.filter (· < i) by
    ext k;by_cases hh : j ∈ S <;> simp [toggle,hh] <;> grind]

theorem phase_twice (i : Fin n) (S : Face n) : phase K i S * phase K i (toggle i S) = 1 := by
  rw [phase_flip,ite_eq_right (lt_irrefl _),phase,← mul_pow]
  simp

theorem phase_swap (h : i≠j) (S : Face n) :
    phase K i S * phase K j (toggle i S) = -(phase K j S * phase K i (toggle j S)) := by
  rw [phase_flip,phase_flip]
  rcases lt_or_gt_of_ne h with e|e
  · simp [e,not_lt.mpr e.le,mul_comm]
  simp [e,not_lt.mpr e.le,mul_comm]

def signX (i : Fin n) : Module.End K (Box n → K) where
  toFun v p := phase K i p.1 * v (toggle i p.1,p.2)
  map_add' := by intros;funext;simp [mul_add]
  map_smul' := by intros;funext;simp [mul_left_comm]

def signY (i : Fin n) : Module.End K (Box n → K) where
  toFun v p := phase K i p.2 * v (p.1,toggle i p.2)
  map_add' := by intros;funext;simp [mul_add]
  map_smul' := by intros;funext;simp [mul_left_comm]

def exteriorPair (n : ℕ) : Pair K (Box n) n where
  R := signX K
  S := signY K
  R2 := by
    intro i v;funext p
    simp [signX,flip_self,← mul_assoc,phase_twice]
  S2 := by
    intro i v;funext p
    simp [signY,flip_self,← mul_assoc,phase_twice]
  RR := by
    intro i j h v;funext p
    simp [signX,flip_pair h,← mul_assoc,phase_swap K h]
  SS := by
    intro i j h v;funext p
    simp [signY,flip_pair h,← mul_assoc,phase_swap K h]
  RS := by
    intro i j v;funext p
    simp [signX,signY,mul_left_comm]

theorem exterior_size (n : ℕ) : Fintype.card (Box n) = 2^(2*n) := by
  simp [Box,Face,Fintype.card_finset,two_mul,pow_add]

end Clifford

open Clifford
theorem Exterior_KPlus {K : Type*} [Field K] [CharZero K]
    (a b : Fin n → K) (U : ℕ → Submodule K (Box n → K))
    (hu : BoardIdeal U) (hn : 2≤n) {m l : ℕ} (h : m+l=n) (ha : l=m+1 ∨ l=m+2) :
    let u := fun j => sz (U j)
    let r := rankJ (exteriorPair K n) a b U
    C n m * (parity (fun i => u i / C n i) m + parity (fun i => u i / C n i) l) +
      reserveK n m * u 0 ≤
      seq (fun i => u i - r i) m + seq (fun i => u i - r i) l :=
  Clifford_KPlus (exteriorPair K n) a b U hu hn h ha

end PermAllN.Wave93B

