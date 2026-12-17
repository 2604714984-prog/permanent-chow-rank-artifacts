module

public import PermExit1P2.DModelEnergy
public import PermExit1P2.DModelLeafRate

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
open scoped Topology
variable {n : ℕ} {y v τ Δ : ℝ}

def amplitude := 4000+16/Tiny.entropyRate

theorem total (hn : 1 ≤ n) (t : 1 ≤ log n) (hy : 0 < y) (u : y ≤ 1)
    (hd : 0 ≤ Δ) (hv : v ≤ y+8*Δ) (ht : τ ≤ 3840*power n 1 20*Δ)
    (hl : (momentOrder n y:ℝ) ≤ n)
    (h : Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n)
    (large : power n 1 4 < momentOrder n y → y ≤ 6/Tiny.entropyRate*power n 3 4*Δ) :
    fee n (momentOrder n y) y v τ ≤ 2*(y/n)+amplitude*(momentError n*(Δ+y/n)) := by
  obtain ⟨a,b,c,_,e⟩ := payment hn t hy hd
  obtain ⟨i,k⟩ := nonneg hn (momentOrder n y)
  have r : 0 < power n 1 20 := by
    have p : (0:ℝ) < n := by exact_mod_cast hn
    unfold power;positivity
  have j : 0 ≤ (16/Tiny.entropyRate)*(momentError n*(Δ+y/n)) :=
    mul_nonneg (div_nonneg (by norm_num) Tiny.entropyPositive.1.le) e
  have d (z : ℝ) : z/power n 1 20*(3840*power n 1 20*Δ) = 3840*(z*Δ) := by
    field_simp
  have first : 1/(n:ℝ)*(2*y+8*Δ) ≤ 2*(y/n)+8*(momentError n*(Δ+y/n)) := by
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a]
  unfold fee amplitude
  apply (add_le_add (mul_le_mul_of_nonneg_left (show v+y ≤ 2*y+8*Δ by linarith) i)
    (mul_le_mul_of_nonneg_left ht k)).trans
  unfold costV costT
  split
  next _ =>
    rw [d]
    linarith only [first,b,j,e]
  next g =>
    have f := largeV hn t hy hd (large (lt_of_not_ge g))
    have l := orderFee hn t hy u hd hl h
    rw [d]
    simp only [div_eq_mul_inv] at first c f l e ⊢
    linarith only [first,c,f,l,e]

theorem mean (R : ℝ) (hr : 0 ≤ R) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, ∀ y v τ Δ : ℝ, 0 < y → y ≤ 1 → 0 ≤ Δ →
      v ≤ y+8*Δ → τ ≤ 3840*power n 1 20*Δ → (momentOrder n y:ℝ) ≤ n →
      Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n →
      (power n 1 4 < momentOrder n y → y ≤ 6/Tiny.entropyRate*power n 3 4*Δ) →
      R*fee n (momentOrder n y) y v τ ≤ E*(y/n)+Δ/8 := by
  have h := momentLimit.const_mul (R*amplitude)
  rw [mul_zero] at h
  refine ⟨2*R+1,by positivity,?_⟩
  filter_upwards [ordinary,h.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
    with n g z y v τ Δ hy u hd hv ht hl k big
  have a := total g.1 g.2.1 hy u hd hv ht hl k big
  have b := mul_le_mul_of_nonneg_right z.le (by positivity : 0 ≤ Δ+y/n)
  have c : 0 ≤ y/n := by positivity
  linarith only [mul_le_mul_of_nonneg_left a hr,b,c]

theorem coarse (R : ℝ) (hr : 0 ≤ R) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, ∀ v τ Δ : ℝ, 0 ≤ Δ →
      v ≤ 1+8*Δ → τ ≤ 3840*power n 1 20*Δ →
      R*fee n (coarseOrder n) 1 v τ ≤ E*(1/n)+Δ/8 := by
  obtain ⟨E,u,g⟩ := mean R hr
  refine ⟨E,u,?_⟩
  filter_upwards [ordinary,g] with n a h v τ Δ hd hv ht
  have p : (1:ℝ) ≤ n := by exact_mod_cast a.1
  have k := a.2.2.2.2.2
  have r : power n 1 4 ≤ n :=
    (Real.rpow_le_rpow_of_exponent_le p (show (1:ℝ)/4 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  have z : momentOrder n 1 = coarseOrder n := by simp [momentOrder,coarseOrder]
  have t := h 1 v τ Δ one_pos le_rfl hd hv ht
  rw [z] at t
  exact t (k.trans r) (by simpa using (show 0 ≤ Δ+1/(n:ℝ) by positivity))
    (fun b => (k.not_gt b).elim)

end Perm86.P2.Bill
