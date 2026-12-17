module

public import PermExit1P2.SwapSplit

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

theorem factorCancel {x m : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ m) (k l : ℕ) :
    (m/(↑(k-1:ℕ)*l))*(↑(k-1:ℕ)*x) ≤ m/l*x := by
  by_cases a : k-1=0
  · simp [a];positivity
  have p : (0:ℝ) < ↑(k-1:ℕ) := by positivity
  rw [div_mul_eq_div_div, mul_comm (↑(k-1:ℕ):ℝ) x]
  by_cases h : l=0
  · simp [h]
  exact le_of_eq (by field_simp)

theorem Full.entropyBound (h : Full D U k l) (f : Flags n → ℝ) (hf : ∀ S, f S=0 ∨ f S=1) :
    entropy D f ≤ ((k:ℝ)+l)/(k*l:ℝ)*flux D D f := by
  generalize e : U.card=m
  induction m generalizing D U k l with
  | zero =>
    have z := h.size
    rw [h.flat (by omega) f hf]
    exact mul_nonneg (by positivity) (fluxPos _ _ _)
  | succ m ih =>
    by_cases a : k=0 ∨ l=0
    · rw [h.flat a f hf]
      exact mul_nonneg (by positivity) (fluxPos _ _ _)
    have hk : 0 < k := by omega
    have hl : 0 < l := by omega
    have hs : k+l=m+1 := h.size.symm.trans e
    have ne : (0:ℝ) < U.card := by rw [e];positivity
    have hp : ∀ S, 0 ≤ f S := fun S => by rcases hf S with t|t <;> linarith
    have w := sum_le_sum (s:=U) (fun i hi => h.split hi hk hl f hp)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,h.crossSum] at w
    have p : ∑ i ∈ U, entropy (inside D i) f ≤ m/(l:ℝ)*flux D D f := by
      have g := sum_le_sum (s:=U) (fun i hi =>
        ih (h.yes hi hk) (by rw [card_erase_of_mem hi,e];omega))
      rw [← mul_sum,h.inSum,← Nat.cast_add,show k-1+l=m by omega] at g
      exact g.trans (factorCancel (fluxPos _ _ _) (by positivity) _ _)
    have q : ∑ i ∈ U, entropy (outside D i) f ≤ m/(k:ℝ)*flux D D f := by
      have g := sum_le_sum (s:=U) (fun i hi =>
        ih (h.no hi hl) (by rw [card_erase_of_mem hi,e];omega))
      rw [← mul_sum,h.outSum,← Nat.cast_add,show k+(l-1)=m by omega,
        mul_comm (k:ℝ) (↑(l-1:ℕ):ℝ)] at g
      exact g.trans (factorCancel (fluxPos _ _ _) (by positivity) _ _)
    apply le_of_mul_le_mul_left _ ne
    apply (w.trans (add_le_add (add_le_add p q) le_rfl)).trans_eq
    have z : (U.card:ℝ) = m+1 := by exact_mod_cast e
    rw [z]
    field_simp

def rate (n k : ℕ) (f : Flags n → ℝ) :=
  volume (univ.powersetCard k) f / n.choose k

def exitCount (D : Finset (Flags n)) (f : Flags n → ℝ) :=
  ∑ S ∈ D, ∑ T ∈ D, if edge S T then max (f S-f T) 0 else 0

theorem twice (D : Finset (Flags n)) (f : Flags n → ℝ) :
    flux D D f = 2*exitCount D f := by
  rw [two_mul,exitCount]
  conv_rhs => rhs;rw [sum_comm]
  rw [flux,← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  have a : edge T S ↔ edge S T := ⟨flip,flip⟩
  simp only [step,a]
  split
  · cases le_total (f S) (f T) with
    | inl h => rw [abs_of_nonpos (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)];ring
    | inr h => rw [abs_of_nonneg (by linarith),max_eq_left (by linarith),max_eq_right (by linarith)];ring
  simp

def beta (n k : ℕ) (f : Flags n → ℝ) :=
  exitCount (univ.powersetCard k) f / (n.choose k*k*↑(n-k:ℕ):ℝ)

theorem layerEntropy (hk : k ≤ n) (f : Flags n → ℝ) (hf : ∀ S, f S=0 ∨ f S=1) :
    rate n k f * log (1/rate n k f) ≤ 2*n*beta n k f := by
  have z := (Full.layer n k hk).entropyBound f hf
  rw [entropy,card_powersetCard,card_univ,Fintype.card_fin,← Nat.cast_add,Nat.add_sub_of_le hk,twice] at z
  have p := Nat.choose_pos hk
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n.choose k)
  apply z.trans_eq
  unfold beta
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_inv_rev,mul_inv_rev]
  have q : (n.choose k:ℝ)*(n.choose k:ℝ)⁻¹=1 := mul_inv_cancel₀ (by positivity)
  linarith only [congrArg (fun x => x*(2*n*exitCount (univ.powersetCard k) f*(k:ℝ)⁻¹*(↑(n-k:ℕ):ℝ)⁻¹)) q]

