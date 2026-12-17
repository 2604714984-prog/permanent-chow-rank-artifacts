module

public import PermExit1P2.DModelLeafRate

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Real Filter
variable {n m j : ℕ} {C v τ : ℝ}

theorem leafMain (hn : 1 ≤ n) (t : 1 ≤ log n) (hm : (n:ℝ)/2 ≤ m)
    (hj : |(j:ℝ)-m/2| ≤ 16*power n 3 4) (ho : 4 < coarseOrder n)
    (hl : (coarseOrder n:ℝ) ≤ 4*log n) (hs : (coarseOrder n:ℝ) ≤ power n 1 4)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) :
    let l := coarseOrder n
    P1.alpha m j l * P1.beta m l ^ 2 * v^(1-1/(l:ℝ)) +
      P1.alpha m j l * P1.twoScales m l v τ ≤
      648*exp (3/2)*(logProducts n/n + power n (-1) 4 * √(log n)*τ) := by
  intro l
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : 0 ≤ power n (-1) 4 := by unfold power;positivity
  have z : 0 < log n := by linarith
  have d : momentOrder n 1 ≤ l := by simp [momentOrder,l,coarseOrder]
  obtain ⟨a,b,c,_⟩ := leafScale hn t hm hj hl hs
  obtain ⟨r,_,s⟩ := envelope hn t
  have e : v^(1-1/(l:ℝ)) ≤ exp (3/2)*2 := (row hn ho d hv.1 one_pos le_rfl).trans
    (mul_le_mul_of_nonneg_left (by linarith [hv.2]) (Real.exp_pos _).le)
  have f : P1.twoScales m l v τ ≤ 2*√(log n)*(exp (3/2)*(τ+1/(n:ℝ)^3)) :=
    (min_le_left _ _).trans (mul_le_mul c (Link.rowBound hn ht one_pos le_rfl l ho d)
      (by positivity) (by positivity))
  have h := hv.1
  have x := mul_le_mul (mul_le_mul a b (sq_nonneg _) (by positivity)) e
    (by positivity) (by positivity)
  have y := mul_le_mul a f (by unfold P1.twoScales;positivity) (by positivity)
  apply (add_le_add x y).trans
  simp only [div_eq_mul_inv] at r s ⊢
  linarith only [mul_le_mul_of_nonneg_left r (Real.exp_pos (3/2)).le,
    mul_le_mul_of_nonneg_left s (Real.exp_pos (3/2)).le,
    show 0 ≤ exp (3/2)*power n (-1) 4*√(log n)*τ by positivity]

theorem leafFee (hn : 1 ≤ n) (t : 1 ≤ log n) (hm : (n:ℝ)/2 ≤ m)
    (hj : |(j:ℝ)-m/2| ≤ 16*power n 3 4) (ho : 4 < coarseOrder n)
    (hl : (coarseOrder n:ℝ) ≤ 4*log n) (hs : (coarseOrder n:ℝ) ≤ power n 1 4)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ τ) (hc : 0 < C) :
    P1.relativeError m j (coarseOrder n) C v τ + C*((coarseOrder n:ℝ)/m)^2 ≤
      2*C*v/n+C*(648*exp (3/2)+64)*(logProducts n/n+power n (-1) 4*√(log n)*τ) := by
  have p : (0:ℝ) < n := by exact_mod_cast hn
  have q : (0:ℝ) < m := by linarith
  have a : v/m ≤ 2*v/n := by
    rw [div_le_div_iff₀ q p]
    linarith only [mul_le_mul_of_nonneg_left hm hv.1]
  have b := leafMain hn t hm hj ho hl hs hv ht
  have c := (leafScale hn t hm hj hl hs).2.2.2
  have g : 0 ≤ power n (-1) 4*√(log n)*τ := by unfold power;positivity
  unfold P1.relativeError
  simp only [div_eq_mul_inv] at a b c ⊢
  linarith only [mul_le_mul_of_nonneg_left a hc.le,mul_le_mul_of_nonneg_left b hc.le,
    mul_le_mul_of_nonneg_left c hc.le, mul_nonneg hc.le g]

theorem leaf (C : ℝ) (hc : 0 < C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ m j : ℕ, (n:ℝ)/2 ≤ m → m ≤ n → j+2 ≤ m →
      |(j:ℝ)-(m:ℝ)/2| ≤ 16*power n 3 4 →
      let l := coarseOrder n
      P1.MomentWindow n m j 2 l 16 4 ∧
        ∀ v τ z : ℝ, v ∈ Set.Icc 0 1 → 0 ≤ τ → v-P1.relativeError m j l C v τ ≤ z →
          v-P1.relativeError m j l C (1-v) τ-C*((l:ℝ)/m)^2 ≤ z →
          v ≤ z + 2*C*min v (1-v)/n + B*(logProducts n/n + power n (-1) 4*√(log n)*τ) := by
  refine ⟨C*(648*exp (3/2)+64),by positivity,?_⟩
  filter_upwards [ordinary,coarseReady] with n r h m j hm hmn room hj
  obtain ⟨hn,t,ho,lo,hl,hs⟩ := r
  refine ⟨⟨hm,by omega,room,hj,ho,lo,h.2⟩,?_⟩
  intro v τ z hv ht a b
  rcases le_total v (1-v) with e|e
  · rw [min_eq_left e]
    have q := leafFee hn t hm hj ho hl hs hv ht hc
    linarith only [q,a,mul_nonneg hc.le (sq_nonneg ((coarseOrder n:ℝ)/m))]
  rw [min_eq_right e]
  have k : 1-v ∈ Set.Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hv.2,sub_le_self _ hv.1⟩
  linarith only [b,leafFee hn t hm hj ho hl hs k ht hc]

end Perm86.P2.Bill
