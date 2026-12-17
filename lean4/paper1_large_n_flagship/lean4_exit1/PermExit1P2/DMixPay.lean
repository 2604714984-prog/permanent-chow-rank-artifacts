module

public import PermExit1P2.DPaid

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset

variable {src : P2NumericInterface} {b n d : ℕ} {hd : oddDegree d} {y z Δ δ H : ℝ}

theorem finePay {m : MomentScale src n b}
    (p : Bill.Allows b n d (m.high d hd).constants m.caps.mom m.caps.err)
    (pr : m.tiny.constants.lex=Tiny.entropyRate) (hy : 0 < y) (u : y ≤ 1)
    (hd₀ : 0 ≤ Δ) (strict : z-y ≤ y/(n:ℝ)^2)
    (gap : Δ+y-z ≤ δ+(1+2*(m.high d hd).constants.iter)*(y/n))
    (ent : Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n)
    (large : power n 1 4 < momentOrder n y → y ≤ 6/Tiny.entropyRate*power n 3 4*Δ)
    (ord : (momentOrder n y:ℝ) ≤ m.caps.mom*√n*log n)
    (pay : Physical.Paid b n d (m.high d hd).constants m.caps.mom
      (momentOrder n y) y Δ δ 0 (y/n)) :
    Δ ≤ m.caps.C*y/n ∧ (b=3 → exp (-m.root) ≤ y) := by
  obtain ⟨_,_,_,_,_,_,o,_,R,U,V,hR,_,_,hu,_,est,fine,_⟩ := p
  obtain ⟨v,τ,hv,ht,cost⟩ := pay R hR (fun N j h v τ hv ht =>
    est N j _ h v τ y hv ht hy u le_rfl)
  simp only [mul_zero,zero_div,add_zero] at cost
  have paid := fine y v τ Δ hy u hd₀ hv ht (ord.trans o) ent large
  have hn : (3:ℝ) ≤ n := by exact_mod_cast m.tiny.subboard.1
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : y/(n:ℝ)^2 ≤ y/n :=
    div_le_div_of_nonneg_left hy.le h₀ (by nlinarith)
  have hp : 0 < y/n := by positivity
  have h : Δ ≤ m.caps.C*(y/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right m.absorb.2 hp.le)
    linarith only [strict,h₁,gap,cost,paid,mul_le_mul_of_nonneg_right hu hp.le]
  refine ⟨by rwa [mul_div_assoc],fun _ => ?_⟩
  have he : m.tiny.constants.lex*log (1/y) ≤ m.caps.C+2 := by
    rw [pr]
    apply le_of_mul_le_mul_right _ hp
    linarith only [ent,h,hp]
  have hx : log (1/y) ≤ m.root := (le_div_iff₀ m.tiny.logCap.1).mpr (by rw [mul_comm];exact he)
  rw [one_div,log_inv] at hx
  rw [← exp_log hy,exp_le_exp]
  linarith only [hx]

theorem coarsePay {m : CoarseScale src n}
    (p : Bill.Allows 3 n d (m.high d hd).constants m.caps.mom m.caps.big)
    (hn : 2 ≤ n) (hl : 1 ≤ log n) (hh : H ≤ (m.high d hd).constants.CH*log n)
    (hi : 0 ≤ (m.high d hd).constants.iter) (hd₀ : 0 ≤ Δ)
    (gap : Δ+y-z ≤ δ+(75694080*log n+(m.high d hd).constants.iter)/n)
    (pay : Physical.Paid 3 n d (m.high d hd).constants m.caps.mom
      (coarseOrder n) 1 Δ δ H (log n/n)) :
    y-m.caps.big*log n/n ≤ z := by
  obtain ⟨_,_,_,_,_,_,_,_,R,U,V,hR,_,hV,_,hcap,est,_,coarse⟩ := p
  have l : momentOrder n 1 ≤ coarseOrder n := by simp [momentOrder,coarseOrder]
  obtain ⟨v,τ,hv,ht,cost⟩ := pay R hR (fun N j h v τ hv ht =>
    est N j _ h v τ 1 hv ht one_pos le_rfl l)
  have paid := coarse v τ Δ hd₀ hv ht
  let D := Tall.size 3 d (m.high d hd).constants.k
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := le_mul_of_one_le_right hV hl
  have e := le_mul_of_one_le_right hi hl
  have f := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*(D:ℝ) by positivity)
  have g := mul_le_mul_of_nonneg_right hcap (show 0 ≤ log n by linarith)
  have h : 2*(V*(1/n)+4*D*H/(n:ℝ)+log n/n)+
      (75694080*log n+(m.high d hd).constants.iter)/n ≤ m.caps.big*log n/n := by
    field_simp
    linarith only [a,e,f,g]
  unfold D at h
  linarith only [gap,cost,paid,h,hd₀]

end Perm86.P2.DMix
