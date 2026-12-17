module

public import PermExit1P2.Bernoulli

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface} {n : ℕ} {e : EndPlan src}

theorem TreeScale.rateRange (r : TreeScale n e) : 0 < r.rates.ρ ∧ r.rates.ρ < 1 := by
  obtain ⟨_,_,a,b,h,_⟩ := r.order
  have g := e.order.2.2.1
  exact ⟨h,by nlinarith⟩

theorem TreeScale.reserveRoom (r : TreeScale n e) (R : Finset (Fin n)) (ht : R.card ≤ r.T) :
    1 < r.rates.reserve n ∧ r.rates.reserve n ≤ Rᶜ.card := by
  have hu := r.rateRange.2
  have h₀ := r.rateRange.1
  have ha := Nat.floor_le (show 0 ≤ r.rates.ρ*n/3 by positivity)
  have h : (r.rates.reserve n:ℝ)*3 ≤ n := by
    unfold RaisedRates.reserve
    linarith [mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) n)]
  have g : r.rates.reserve n*3 ≤ n := by exact_mod_cast h
  have v : 2*r.T < n := r.time.1
  rw [card_compl,Fintype.card_fin]
  exact ⟨r.reserve.1,by omega⟩

universe u
variable {K : Type u} [Field K]

theorem liveLoss (r : TreeScale n e) (L : Parent K n) (R : Finset (Fin n))
    (ht : R.card ≤ r.T) (live : forcedMean L R r.rates.ρ ≤ r.rates.stop)
    (q : ℕ) (hq : 0 < q) (ha : q+1 ≤ r.rates.reserve n) :
    let U := forcedMean L R r.rates.ρ
    let cap := 32*U/(r.rates.ρ^2*n)
    zeroSites L R = ∅ ∧ defectMean L R q/q ≤ cap ∧
      (∀ i ∉ R, defectMean L (insert i R) q/q ≤ cap) ∧ cap ≤ 8/(25*(n:ℝ)) := by
  let k := r.rates.reserve n
  let p := r.rates.ρ
  let m := Rᶜ.card
  let U := forcedMean L R p
  have hm : m + R.card = n := by
    unfold m
    rw [card_compl,Fintype.card_fin,Nat.sub_add_cancel (by simpa using card_le_univ R)]
  obtain ⟨hp,hp'⟩ := r.rateRange
  obtain ⟨hk,hk'⟩ := r.reserveRoom R ht
  have hk₁ : (1:ℝ) < k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := r.time.1;omega)
  have hpk : p*n/4 ≤ (k:ℝ)-1 := r.reserve.2.1
  have hr : totalMean L R k ≤ 2*U :=
    reserveMean L R p hp.le hp'.le (by exact lt_trans (by decide) hk) ht r.reserve.2.2.2
  have hn₀ : 0 ≤ totalMean L R k :=
    div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
  have hu : 0 ≤ U := by linarith
  have hstop : U ≤ p^2/100 := live
  obtain ⟨h₁,h₂,h₃⟩ := r.repin U ⟨hu,live⟩
  obtain ⟨_,_,a,b,c⟩ := repin L R m k q hm hq ha hk'
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hmul := mul_le_mul hmn hr hn₀ hn.le
  have pp : 0 < p := hp
  have pp' : p < 1 := hp'
  refine ⟨?_,a.trans ((div_le_div_of_nonneg_right hr hk₀.le).trans (h₁.trans h₂)),?_,h₃⟩
  · have eq : (zeroSites L R).card = 0 := by
      by_contra h
      have hpos : (1:ℝ) ≤ (zeroSites L R).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      have g := (mul_le_mul_of_nonneg_right hpos hk₀.le).trans (c.trans hmul)
      have hz : 2*U ≤ p/4 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hz hn.le]
    exact card_eq_zero.mp eq
  · intro i hi
    apply (b i hi).trans
    apply le_trans _ h₂
    change (m:ℝ)*totalMean L R k/((k:ℝ)*(k-1:ℝ)) ≤ 8*U/(p*((k:ℝ)-1))
    have hv : 0 < (k:ℝ)-1 := by linarith
    rw [← div_div, ← div_div]
    apply div_le_div_of_nonneg_right _ hv.le
    rw [div_le_div_iff₀ hk₀ pp]
    linarith only [mul_le_mul_of_nonneg_right hmul pp.le,
      mul_le_mul_of_nonneg_right hpk hu,hu]
