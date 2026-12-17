module

public import PermExit1P2.DOutCharges

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Quad

variable {m d h x : ℕ} {z : EndPlan src}

def pWeight (m d h x : ℕ) := (Nat.choose (m-h) (d-x):ℝ)/m.choose d

theorem chooseNext {k j : ℕ} (a : j < k) :
    (k.choose (j+1):ℝ) = k.choose j*((k:ℝ)-j)/((j:ℝ)+1) :=
  (eq_div_iff (by positivity)).mpr (chooseStepReal a.le)

theorem pNext (hd : h ≤ d) (hm : d+h < m) (hx : x ≤ h) :
    pWeight m (d+1) h x = pWeight m d h x*factor ((m:ℝ)-d) (d+1) h x := by
  have e : (h:ℝ) ≤ d := by exact_mod_cast hd
  have f : (d:ℝ)+h < m := by exact_mod_cast hm
  have g : (x:ℝ) ≤ h := by exact_mod_cast hx
  have q : 0 < (d:ℝ)+1-x := by linarith
  have p : 0 < (m:ℝ)-d := by linarith [Nat.cast_nonneg (α:=ℝ) h]
  have j : 0 < (d:ℝ)-x+1 := by linarith
  have k : 0 < (m.choose d:ℝ) := by exact_mod_cast Nat.choose_pos (show d ≤ m by omega)
  rw [ratioForm (by linarith) (by linarith) (by positivity) g]
  unfold pWeight
  rw [show d+1-x=d-x+1 by omega,chooseNext (show d-x < m-h by omega),
    chooseNext (show d < m by omega),Nat.cast_sub (by omega : x ≤ d),Nat.cast_sub (by omega : h ≤ m)]
  field_simp
  ring

theorem pRatio (lo : h+2 ≤ d) (hi : h+2+d ≤ m) (hx : x ≤ h) :
    pWeight m (d+2) h x = pWeight m d h x*patternRatio m d h x := by
  have a := pNext (show h ≤ d+1 by omega) (show d+1+h < m by omega) hx
  have b := pNext (show h ≤ d by omega) (show d+h < m by omega) hx
  rw [a,b]
  simp [patternRatio,prod_range_succ,factor,sub_add_eq_sub_sub,mul_assoc,div_mul_div_comm]

theorem factorBand {A B H X N : ℝ} (n : 0 < N) (a : H < A) (b : N ≤ 4*B)
    (q : 16*H ≤ N) (x : X ∈ Set.Icc 0 H) :
    0 ≤ factor A B H X ∧ factor A B H X ≤ 1+16*H/N := by
  have h := x.1.trans x.2
  have c : H < B := by linarith
  have u : 0 < B-X := by linarith [x.2]
  have v : 0 < A := h.trans_lt a
  have w : 0 < B := h.trans_lt c
  have y : 0 < A-H+X := by linarith [x.1]
  rw [ratioForm a c h x.2]
  refine ⟨by positivity,le_trans (b:= B/(B-X)) ?_ ?_⟩
  · rw [div_le_div_iff₀ (by positivity) u]
    have g := mul_le_mul_of_nonneg_left (show A-H+X ≤ A by linarith [x.2])
      (by positivity : 0 ≤ B*(B-X))
    linarith only [g]
  rw [div_le_iff₀ u,add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',
    le_div_iff₀ n]
  linarith only [mul_le_mul_of_nonneg_right x.2 n.le,
    mul_le_mul_of_nonneg_right (show N ≤ 16*(B-X) by linarith [x.2]) h]

theorem ratioBand (r : ReturnScale n z) (hw : reachable n r.quad.T m d)
    (hc : h ≤ r.quad.hMax) {X : ℝ} (hx : X ∈ Set.Icc (0:ℝ) h) :
    0 ≤ patternRatio m d h X ∧ patternRatio m d h X ≤ 2 := by
  obtain ⟨a,b,_⟩ := r.quad.room _ _ hw
  change r.quad.hMax+2 ≤ d at a
  change r.quad.hMax+2+d ≤ m at b
  have nd : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have pn : 0 < (n:ℝ) := by
    exact_mod_cast (show 0 < n by have := r.quad.sel.tree.raised.head.1;omega)
  have size := (r.weights _ _ hw).2.2.2.2
  rw [div_le_iff₀ nd,add_mul,one_mul,div_mul_eq_mul_div,← sub_le_iff_le_add',
    le_div_iff₀ pn] at size
  have w : (n:ℝ) ≤ 4*d := by linarith
  have c : 16*(r.quad.hMax:ℝ)/n ≤ 1 := by
    nlinarith [r.change.2.2]
  have l : (h:ℝ) ≤ r.quad.hMax := by exact_mod_cast hc
  have j : 16*(h:ℝ) ≤ n := by linarith [(div_le_one pn).mp c]
  have m₀ : (r.quad.hMax:ℝ)+2+d ≤ m := by exact_mod_cast b
  have g := factorBand pn (show (h:ℝ)<(m:ℝ)-d by linarith)
    (show (n:ℝ) ≤ 4*(d+1:ℝ) by linarith) j hx
  have k := factorBand pn (show (h:ℝ)<(m:ℝ)-d-1 by linarith)
    (show (n:ℝ) ≤ 4*((d:ℝ)+1+1) by linarith) j hx
  have e : patternRatio m d h X = factor ((m:ℝ)-d) (d+1) h X*
      factor ((m:ℝ)-d-1) (d+1+1) h X := by
    simp [patternRatio,prod_range_succ,factor,div_mul_div_comm]
  rw [e]
  refine ⟨mul_nonneg g.1 k.1, le_trans (mul_le_mul g.2 k.2 k.1 (by positivity)) ?_⟩
  rw [← sq]
  apply le_trans _ r.change.2.2
  gcongr
