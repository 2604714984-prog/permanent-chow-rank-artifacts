import PTailRate
import PermExit1P3.Gauss

/-! Lemma 52. The central product includes the empty product. Each
entropy estimate uses the integer binomial indices in the statement. -/
noncomputable section
namespace Paper1.Entropy
open PermExit1P3 Real Finset
set_option maxHeartbeats 1400000

theorem central_product {n u : ℕ} (hn : 2 ≤ n) (hu : u ≤ n/2) :
    layer n (n/2-u) / layer n (n/2) =
      ∏ b ∈ range u, (1 - ((n:ℝ) - 2*(↑(n/2:ℕ):ℝ) + 2*b + 1) /
        ((n:ℝ) - (↑(n/2:ℕ):ℝ) + b + 1)) ∧
    layer n (n/2-u) / layer n (n/2) ≤ exp (-((u:ℝ)^2)/n) := by
  have hd := Book.layerPos (Nat.div_le_self n 2)
  refine ⟨?_,(div_le_iff₀ hd).mpr ?_⟩
  · induction u with
    | zero => simp [hd.ne']
    | succ u ih =>
      let i := n/2-(u+1)
      have e : i+1 = n/2-u := by unfold i; omega
      have er : (↑(n/2:ℕ):ℝ) = (i:ℝ)+1+u := by
        exact_mod_cast (show n/2 = i+1+u by omega)
      have p : 0 < (n:ℝ)-i := sub_pos.mpr (by exact_mod_cast (show i < n by omega))
      have a : layer n (i+1)*(i+1) = layer n i*((n:ℝ)-i) := by
        rw [← Nat.cast_sub (by omega : i ≤ n)]
        unfold layer
        exact_mod_cast Nat.choose_succ_right_eq n i
      have f : (1 - ((n:ℝ) - 2*(↑(n/2:ℕ):ℝ) + 2*u + 1) /
            ((n:ℝ) - (↑(n/2:ℕ):ℝ) + u + 1)) = ((i:ℝ)+1)/(n-i) := by
        rw [show (n:ℝ) - (↑(n/2:ℕ):ℝ) + u + 1 = n-i by linarith]
        field_simp
        linarith
      rw [prod_range_succ,← ih (by omega),f,← e,div_mul_div_comm,a]
      change layer n i / _ = _
      field_simp
  · rw [mul_comm]
    exact gaussian n u hu

/-- Explicit logarithmic remainders suffice already for every n ≥ 2.
The last two numerators use G itself before any height subtraction. -/
theorem bounds {n : ℕ} (hn : 2 ≤ n) :
    layer n (cut n) / layer n (n/2) ≤
      (2:ℝ)^(-(3/100:ℝ)*n + 4000*log n) ∧
    (G n:ℝ) * midCount n / (layer n (cut n))^2 ≤
      (2:ℝ)^(-(1/10000:ℝ)*n + 4000*log n) ∧
    (G n:ℝ) * layer (n/2+cut n-1) (cut n) / (layer n (cut n))^2 ≤
      (2:ℝ)^(-(494/10000:ℝ)*n + 4000*log n) := by
  let k := n/1000
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have a : layer (1000*k) (390*k) ≤ layer n (cut n) := by
    unfold cut k; apply padded <;> omega
  have b : layer n (cut n) ≤ layer (1000*(k+1)) (390*(k+1)) := by
    unfold cut k; apply padded <;> omega
  have c : midCount n ≤ layer (952*(k+1)) (390*(k+1)) := by
    change layer (midWidth n+cut n-1) (cut n) ≤ _
    unfold midWidth cut k; apply padded <;> omega
  have d : layer (n/2+cut n-1) (cut n) ≤ layer (890*(k+1)) (390*(k+1)) := by
    unfold cut k; apply padded <;> omega
  have pa := Book.layerPos (show 390*k ≤ 1000*k by omega)
  have pc := pa.trans_le a
  have pm : 0 < midCount n := Book.layerPos
    (show cut n ≤ midWidth n+cut n-1 by unfold midWidth; omega)
  have pt := Book.layerPos (show cut n ≤ n/2+cut n-1 by omega)
  have hd := Book.layerPos (Nat.div_le_self n 2)
  have lo := (blockLog 1000 k (by decide)).1.trans (log_le_log pa a)
  have hi := (log_le_log pc b).trans (blockLog 1000 (k+1) (by decide)).2
  have mi := (log_le_log pm c).trans (blockLog 952 (k+1) (by decide)).2
  have ti := (log_le_log pt d).trans (blockLog 890 (k+1) (by decide)).2
  push_cast at lo hi mi ti
  have s : (1000:ℝ)*k ≤ n := by exact_mod_cast (by unfold k; omega : 1000*k ≤ n)
  have s' : (n:ℝ) ≤ 1000*k+1000 := by exact_mod_cast (by unfold k; omega : n ≤ 1000*k+1000)
  have ll : log 2 ≤ log n := log_le_log (by norm_num) hn'
  have l0 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have l2 : 0 ≤ log 2 := by linarith
  have ll2 := mul_le_mul_of_nonneg_right l0 (l2.trans ll)
  have k₁ := mul_le_mul_of_nonneg_right s l2
  have k₂ := mul_le_mul_of_nonneg_right s' l2
  have plus : log ((n:ℝ)+1) ≤ log n + log 2 := by
    rw [← log_mul hp.ne' (by norm_num)]
    exact log_le_log (by positivity) (by linarith)
  have plus' := (log_le_log (by positivity) (add_le_add_left s 1)).trans plus
  have price (z δ : ℝ) (hz : 0 < z)
      (est : (n:ℝ)*log 2 + log z - 2*log (layer n (cut n)) ≤
        (-δ*n + 4000*log n)*log 2) :
      (G n:ℝ)*z/(layer n (cut n))^2 ≤ (2:ℝ)^(-δ*n+4000*log n) := by
    have g : (G n:ℝ) ≤ 2^n := by
      unfold G
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le n 1))
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g hz.le) (sq_nonneg _)).trans
    rw [← Real.log_le_log_iff (by positivity) (by positivity), log_div (by positivity) (by positivity),
      log_mul (by positivity) hz.ne',log_pow,log_pow,Real.log_rpow (by norm_num)]
    push_cast
    exact est
  refine ⟨?_,price _ _ pm ?_,price _ _ pt ?_⟩
  · have middle := log_le_log (by positivity) (centralLower n)
    change log ((2:ℝ)^n) ≤ log (((n:ℝ)+1)*layer n (n/2)) at middle
    rw [log_pow,log_mul (by positivity) hd.ne'] at middle
    have h970 := mul_le_mul_of_nonneg_left slopeUpper.le (show 0 ≤ (k:ℝ)+1 by positivity)
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_div pc.ne' hd.ne',
      Real.log_rpow (by norm_num)]
    linarith only [hi,h970,k₁,middle,plus,ll,ll2,l2]
  · have gap := mul_le_mul_of_nonneg_left slopeGap.le (Nat.cast_nonneg (α:=ℝ) k)
    have top : slope 952 ≤ 940*log 2 := by linarith [slopeGap,slopeUpper]
    linarith only [lo,mi,plus',k₂,gap,top,ll,ll2,l2]
  · have gap := mul_le_mul_of_nonneg_left Tail.slope_tail.le (Nat.cast_nonneg (α:=ℝ) k)
    have top : slope 890 ≤ 900*log 2 := by linarith [Tail.slope_tail,slopeUpper]
    linarith only [lo,ti,plus',k₂,gap,top,ll,ll2,l2]

end Paper1.Entropy
