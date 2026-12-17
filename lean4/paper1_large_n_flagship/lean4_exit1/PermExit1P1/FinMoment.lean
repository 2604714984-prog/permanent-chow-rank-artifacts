module

public import PermExit1P1.OrderRows

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {I : Type} [Fintype I] [Nonempty I] {f g : I → ℝ} {p l C : ℝ}

def FinMoment (p C : ℝ) (f : I → ℝ) : Prop :=
  0 ≤ C ∧ (∀ i, 0 ≤ f i) ∧ ∑ i, (f i)^p ≤ (Fintype.card I:ℝ)*C^p

theorem FinMoment.mono (hf : FinMoment p C f) (hl : 0 < l) (hp : l ≤ p) :
    FinMoment l C f := by
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by unfold k;exact_mod_cast Fintype.card_pos
  have ht : 1 ≤ p/l := (one_le_div hl).mpr hp
  have hw : ∑ _ : I, k⁻¹ = 1 := by rw [sum_const,card_univ,nsmul_eq_mul];exact mul_inv_cancel₀ hk.ne'
  have hj := (convexOn_rpow ht).map_sum_le (fun _ _ => inv_nonneg.mpr hk.le) hw
    (p := fun i => (f i)^l) (fun i _ => rpow_nonneg (hf.2.1 i) _)
  simp only [smul_eq_mul,← Real.rpow_mul (hf.2.1 _),mul_div_cancel₀ _ hl.ne',
    ← Finset.mul_sum] at hj
  have h1 := mul_le_mul_of_nonneg_left hf.2.2 (inv_nonneg.mpr hk.le)
  change _ ≤ k⁻¹*(k*C^p) at h1
  rw [inv_mul_cancel_left₀ hk.ne'] at h1
  refine ⟨hf.1,hf.2.1, (inv_mul_le_iff₀ hk).mp ?_⟩
  have h2 := hj.trans h1
  have h3 : 0 ≤ ∑ i, f i ^ l := sum_nonneg fun i _ => rpow_nonneg (hf.2.1 _) _
  rw [← Real.rpow_le_rpow_iff (by positivity) (rpow_nonneg hf.1 l)
    (show 0 < p/l by linarith),← Real.rpow_mul hf.1,mul_div_cancel₀ _ hl.ne']
  exact h2

omit [Nonempty I] in
theorem FinMoment.weaken (hf : FinMoment p C f) (hp : 0 ≤ p)
    {B : ℝ} (h : C ≤ B) : FinMoment p B f :=
  ⟨hf.1.trans h,hf.2.1,hf.2.2.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hf.1 h hp) (by positivity))⟩

def rankPower (N m : ℕ) (l : ℝ) := l + 4*m*√(√((N:ℝ)/m))

def rowCost (N m : ℕ) (l : ℝ) :=
  exp 1 * (4*√(rankPower N m l)) * √(2*m) / (m:ℝ)

theorem rankCount {N m : ℕ} (hm : 0 < m) (hn : m ≤ N) {l : ℝ} (hl : 0 ≤ l) :
    (N.choose m:ℝ)*4^m ≤ exp (rankPower N m l) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  have hN : (0:ℝ) < N := hp.trans_le (by exact_mod_cast hn)
  let x := (m:ℝ)/N
  let y := (N:ℝ)/m
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have h1 : (N.choose m:ℝ)*x^m ≤ (x+1)^N := by
    rw [add_pow]
    simpa [mul_comm] using single_le_sum (s := range (N+1))
      (f := fun i => x^i*1^(N-i)*(N.choose i:ℝ)) (fun _ _ => by positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hn))
  have h2 := h1.trans (pow_le_pow_left₀ (by positivity) (add_one_le_exp x) N)
  have h3 : (N.choose m:ℝ) ≤ exp (m:ℝ)*y^m := by
    rw [← exp_nat_mul,show (N:ℝ)*x = m by unfold x; field_simp] at h2
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ y^m))
    rw [mul_assoc,← mul_pow,show x*y = 1 by unfold x y; field_simp,one_pow,mul_one]
  let r := √(√y)
  have hr : y ≤ exp (4*(r-1)) := by
    have h : r ≤ exp (r-1) := by simpa using add_one_le_exp (r-1)
    have hh := pow_le_pow_left₀ (by unfold r;positivity) h 4
    rw [show r^4 = y by unfold r;rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt
      (by positivity),sq_sqrt hy.le],← exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have h4 : (4:ℝ) ≤ exp 3 := by linarith [add_one_le_exp 3]
  refine (mul_le_mul (h3.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy.le hr m) (exp_pos _).le)) (pow_le_pow_left₀
      (by norm_num) h4 m) (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  change _ ≤ l + 4*m*r
  linarith

end Perm86.P1
