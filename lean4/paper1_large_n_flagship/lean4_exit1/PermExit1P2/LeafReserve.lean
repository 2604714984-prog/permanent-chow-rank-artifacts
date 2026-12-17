module

public import PermExit1P2.OpenSite
public import PermExit1P2.FinalQuad

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex
open Starting Quad

variable {z : EndPlan src} {r : TreeScale n z} {a : QuadScale n z}

theorem sparse (r : TreeScale n z) (L : Parent K n) (R : Flags n)
    (ht : R.card ≤ r.T) (live : forcedMean L R r.rates.ρ ≤ r.rates.stop)
    (X : Space K m 1) (hm : m+R.card=n)
    (hw : avgDefect X (r.rates.reserve n) ≤ totalMean L R (r.rates.reserve n))
    (q : ℕ) (hq : 0 < q) (ha : q+1 ≤ r.rates.reserve n) :
    (∀ i, ∃ x ∈ X, site x i ≠ 0) ∧ siteDefect X ∅ q/q ≤ 1/(n:ℝ) ∧
      ∀ i, siteDefect X {i} q/q ≤ 1/(n:ℝ) := by
  obtain ⟨M,f⟩ := represent X
  let k := r.rates.reserve n
  let p := r.rates.ρ
  let U := forcedMean L R p
  obtain ⟨hp,hp'⟩ := r.rateRange
  obtain ⟨hk,hk'⟩ := r.reserveRoom R ht
  have hk₁ : (1:ℝ) < k := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := r.time.1;omega)
  have hpk : p*n/4 ≤ (k:ℝ)-1 := r.reserve.2.1
  have hr : totalMean M ∅ k ≤ 2*U := by
    rw [f.total]
    exact hw.trans (reserveMean L R p hp.le hp'.le (by omega) ht r.reserve.2.2.2)
  have hn₀ := Initial.totalPos M ∅ k
  have hu : 0 ≤ U := by linarith
  have hstop : U ≤ p^2/100 := live
  obtain ⟨h₁,h₂,h₃⟩ := r.repin U ⟨hu,live⟩
  have sm : 8/(25*(n:ℝ)) ≤ 1/(n:ℝ) := by field_simp;norm_num
  have st := h₂.trans (h₃.trans sm)
  rw [card_compl,Fintype.card_fin] at hk'
  obtain ⟨_,_,d,b,c⟩ := repin M ∅ m k q (by simp) hq ha (by unfold k;omega)
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hmul := mul_le_mul hmn hr hn₀ hn.le
  have pp : 0 < p := hp
  have pp' : p < 1 := hp'
  refine ⟨?_,?_,?_⟩
  · intro i
    have l : M i ∉ slotSpan M ∅ := by
      intro hi
      have he : i ∈ zeroSites M ∅ := mem_filter.mpr ⟨by simp,hi⟩
      have hpos : (1:ℝ) ≤ (zeroSites M ∅).card := by exact_mod_cast card_pos.mpr ⟨i,he⟩
      have g := (mul_le_mul_of_nonneg_right hpos hk₀.le).trans (c.trans hmul)
      have hz : 2*U ≤ p/4 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hz hn.le]
    obtain ⟨x,hx,_,hx'⟩ := f.direction l
    exact ⟨x,hx,hx'⟩
  · rw [← repinPrice f]
    exact d.trans ((div_le_div_of_nonneg_right hr hk₀.le).trans (h₁.trans st))
  intro i
  rw [← repinPrice f]
  apply (b i (by simp)).trans
  apply le_trans _ st
  change (m:ℝ)*totalMean M ∅ k/((k:ℝ)*(k-1:ℝ)) ≤ 8*U/(p*((k:ℝ)-1))
  have hv : 0 < (k:ℝ)-1 := by linarith
  rw [← div_div, ← div_div]
  apply div_le_div_of_nonneg_right _ hv.le
  rw [div_le_div_iff₀ hk₀ pp]
  linarith only [mul_le_mul_of_nonneg_right hmul pp.le,mul_le_mul_of_nonneg_right hpk hu,hu]
