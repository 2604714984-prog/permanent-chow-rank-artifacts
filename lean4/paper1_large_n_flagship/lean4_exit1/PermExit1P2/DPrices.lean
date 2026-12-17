module

public import PermExit1P2.DPhysical
public import PermExit1P2.DFold
public import PermExit1P2.DModelMean
public import PermExit1P2.DModelBill
public import PermExit1P2.MomentUse

@[expose] public section
noncomputable section
namespace Perm86.P2.Bill
open Filter Real Physical
open scoped Topology

def Allows (b n d : ℕ) (w : HighConstants) (M E : ℝ) : Prop :=
  let D := Tall.size b d w.k
  let a := pair D w.γ 16 M
  0 < M ∧ a.2 ≤ n ∧ fitsWindow n b d w ∧
  6*(↑(b+D):ℝ) < n ∧ 6 ≤ Tiny.entropyRate * power n 1 4 ∧
  prefixRoom n 3 sam ∧ M*√n*log n ≤ n ∧
  (∀ t h N, afterCut n t h N w.CH →
     (t:ℝ)+h+(b+D:ℕ) ≤ (n:ℝ)/128 ∧ 2*t*ratio n (b+D) ≤ 1 ∧
       drift n D*(16*t) ≤ 1/8) ∧
  ∃ R U V : ℝ, 0 ≤ R ∧ 0 ≤ U ∧ 0 ≤ V ∧
    2*(U+1)+2*w.iter ≤ E ∧ 2*(V+4*D*w.CH+1)+75694080+w.iter ≤ E ∧
    (∀ N j l : ℕ, P1.MomentWindow n N j D l 16 M →
      ∀ v τ y : ℝ, 0 ≤ v → 0 ≤ τ → 0 < y → y ≤ 1 → momentOrder n y ≤ l →
        P1.relativeError N j l a.1 v τ ≤ R * fee n l y v τ) ∧
    (∀ y v τ Δ : ℝ, 0 < y → y ≤ 1 → 0 ≤ Δ → v ≤ y+8*Δ →
        τ ≤ 3840*power n 1 20*Δ → (momentOrder n y:ℝ) ≤ n →
        Tiny.entropyRate*log (1/y)*(y/n) ≤ Δ+y/n →
        (power n 1 4 < momentOrder n y → y ≤ 6/Tiny.entropyRate*power n 3 4*Δ) →
        R*fee n (momentOrder n y) y v τ ≤ U*(y/n)+Δ/8) ∧
    ∀ v τ Δ : ℝ, 0 ≤ Δ → v ≤ 1+8*Δ → τ ≤ 3840*power n 1 20*Δ →
        R*fee n (coarseOrder n) 1 v τ ≤ V*(1/n)+Δ/8

theorem orderRoom (M : ℝ) : ∀ᶠ n : ℕ in atTop, M*√n*log n ≤ n := by
  filter_upwards [High.logRoom M 0 (by norm_num : (0:ℝ)<1/2)] with n a
  rw [add_zero,← Real.sqrt_eq_rpow] at a
  rw [mul_right_comm]
  exact (mul_le_mul_of_nonneg_right a (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

theorem allows (b d : ℕ) (w : HighConstants) (M : ℝ) (hm : 0 < M) :
    ∃ E₀ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ E ≥ E₀, Allows b n d w M E := by
  let D := Tall.size b d w.k
  let a := pair D w.γ 16 M
  have hc : 0 ≤ a.1 := by
    unfold a pair price
    split
    · next h => exact (P1.chosenPairPos _ h.1 _ _ _ h.2).1.le
    · exact zero_le_one
  obtain ⟨R,pr,br⟩ := uniform _ M hc hm
  obtain ⟨U,pu,bu⟩ := mean R pr.le
  obtain ⟨V,pv,bv⟩ := coarse R pr.le
  refine ⟨max (2*(U+1)+2*w.iter) (2*(V+4*D*w.CH+1)+75694080+w.iter),?_⟩
  filter_upwards [eventually_ge_atTop a.2,windowReady b d w,Link.eventualSize,
    eventually_ge_atTop (6*(b+D)+1),prefixEventually 3 Tiny.rate.1,orderRoom M,
    High.shortCut w.CH (b+D) (by norm_num : (0:ℝ)<1/128),
    sublinearRoom (C:=6000*(↑(b+D):ℝ)) (by norm_num : (0:ℝ)<19/20) (by norm_num)
      (by norm_num : (0:ℝ)<1),br,bu,bv] with n hn hw g u z o cut t s f k E h
  have pos : (0:ℝ)<n := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hm,hn,hw,by exact_mod_cast (show 6*(b+D)<n by omega),g,z,o,?_,R,U,V,pr.le,pu.le,pv.le,
    (le_max_left _ _).trans h,(le_max_right _ _).trans h,?_,f,k⟩
  · intro i j N y
    have q := cut i j N y
    have x := mul_le_mul_of_nonneg_left y.1 (Nat.cast_nonneg (α:=ℝ) (b+D))
    change 6000*(↑(b+D):ℝ)*power n 19 20 ≤ 1*n at t
    have j₀ := mul_le_mul_of_nonneg_right
      (show (D:ℝ) ≤ ↑(b+D) by exact_mod_cast (show D ≤ b+D by omega)) (Nat.cast_nonneg (α:=ℝ) i)
    refine ⟨by linarith only [q],?_,?_⟩
    · rw [ratio,← mul_div_assoc,div_le_iff₀ pos]
      linarith only [t,x,pos]
    rw [drift,div_mul_eq_mul_div,div_le_iff₀ pos]
    linarith only [t,x,pos,j₀]
  · intro N j l H
    exact s N j l H.1 H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2.2

end Perm86.P2.Bill
