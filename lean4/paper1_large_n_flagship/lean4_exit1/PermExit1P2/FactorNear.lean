module

public import PermExit1P2.Tangent

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

namespace Ratio

theorem prodNear {a b u v : ℝ} (ha : |a-1| ≤ u) (hb : |b-1| ≤ v) (bb : |b| ≤ 2) :
    |a*b-1| ≤ 2*u+v := by
  rw [show a*b-1=(a-1)*b+(b-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,mul_comm (2:ℝ)]
  exact add_le_add (mul_le_mul ha bb (abs_nonneg _) ((abs_nonneg _).trans ha)) hb

theorem fractionNear {n r a b : ℝ} (hn : 0 < n) (hb : n/8 ≤ b) (diff : |a-b| ≤ r) :
    |a/b-1| ≤ 8*r/n := by
  have h : 0 < b := by linarith
  rw [div_sub_one h.ne',abs_div,abs_of_pos h]
  exact (div_le_div₀ ((abs_nonneg _).trans diff) diff (by positivity : 0 < n/8) hb).trans_eq
    (by ring)

theorem fractionSmall {n r a b : ℝ} (hn : 0 < n) (hb : n/8 ≤ b)
    (hr : 8*r ≤ n) (diff : |a-b| ≤ r) : |a/b| ≤ 2 := by
  have h := abs_le.mp ((fractionNear hn hb diff).trans
    ((div_le_one hn).mpr hr))
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem firstFactor {m n u h q : ℝ} (hn : 1 ≤ n) (hm : n/2 ≤ m) (hm' : m ≤ n)
    (hu : n/4 ≤ u) (hv : n/4 ≤ m-u) (hh : 0 ≤ h) (hr : 8*(1+h) ≤ n)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    let a := m-u-q
    let b := u+1+q
    let x := h*(u/m)
    |factor a b h x - 1| ≤ 384*h/n^2 ∧ |factor a b h x| ≤ 2 := by
  let a := m-u-q
  let b := u+1+q
  let x := h*(u/m)
  have pn : 0 < n := by linarith
  have pm : 0 < m := by linarith
  have hx : x ≤ h := mul_le_of_le_one_right hh ((div_le_one pm).mpr (by linarith))
  have ap : n/8 ≤ a := by unfold a;linarith
  have bp : n/8 ≤ b-x := by unfold b;linarith
  have ha : h < a := by unfold a;linarith
  have hb : h < b := by unfold b;linarith
  have hp : 0 < a := by linarith
  have hq₁ : 0 < b-x := by linarith
  have h₀ : 0 ≤ a+q*(m+1) := by positivity
  have id : factor a b h x-1 = -(h*(a+q*(m+1)))/(m*a*(b-x)) := by
    rw [ratioForm ha hb hh hx]
    field_simp
    unfold x a b
    field_simp
    ring
  have lo := mul_le_mul (mul_le_mul hm ap (by positivity) pm.le) bp (by positivity) (by positivity)
  have hi : a+q*(m+1) ≤ 3*n := by unfold a;nlinarith
  have g : |factor a b h x-1| ≤ 384*h/n^2 := by
    rw [id,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hh h₀),abs_of_pos (by positivity)]
    apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hi hh) (by positivity) lo).trans_eq
    field_simp
    ring
  have ge : 0 < factor a b h x := by
    rw [ratioForm ha hb hh hx]
    have pp : 0 < b := by linarith
    have h₁ : 0 ≤ x := by
      have : 0 < u := by linarith
      unfold x
      positivity
    have py : 0 < a-h+x := by linarith
    positivity
  have le : factor a b h x ≤ 1 := sub_nonpos.mp (id.trans_le
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hh h₀)) (by positivity)))
  exact ⟨g,(abs_of_pos ge).trans_le (by linarith)⟩

