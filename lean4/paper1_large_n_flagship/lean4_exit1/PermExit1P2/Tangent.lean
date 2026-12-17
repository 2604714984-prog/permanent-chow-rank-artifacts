module

public import PermExit1P2.ReturnScale
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

def factor (a b h x : ℝ) := (1-(h-x)/a)/(1-x/b)
def slopeAt (a b h x : ℝ) := b*(a+b-h)/(a*(b-x)^2)

theorem ratioForm {a b h x : ℝ} (ha : h < a) (hb : h < b) (hh : 0 ≤ h) (hx : x ≤ h) :
    factor a b h x = b*(a-h+x)/(a*(b-x)) := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hg : 0 < b-x := by linarith
  unfold factor
  rw [show 1-x/b=(b-x)/b by field_simp]
  field_simp
  ring

theorem ratioSlope {a b h x : ℝ} (ha : h < a) (hb : h < b) (hh : 0 ≤ h) (hx : x ≤ h) :
    HasDerivAt (factor a b h) (slopeAt a b h x) x := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hg : 0 < b-x := by linarith
  have he : 1-x/b=(b-x)/b := by field_simp
  have hn : 1-x/b ≠ 0 := by rw [he];positivity
  have hu := (hasDerivAt_id' x).const_sub h
  have ht := (hu.div_const a).const_sub 1
  have hv := ((hasDerivAt_id' x).div_const b).const_sub 1
  convert ht.div hv hn using 1
  · rfl
  unfold slopeAt
  rw [he]
  field_simp
  ring

theorem ratioSupport {a b h x y : ℝ} (ha : h < a) (hb : h < b) (hh : 0 ≤ h)
    (hx : x ∈ Set.Icc 0 h) (hy : y ∈ Set.Icc 0 h) :
    0 < factor a b h x ∧ 0 < slopeAt a b h x ∧
    slopeAt a b h x*(y-x) ≤ factor a b h y-factor a b h x ∧
    0 ≤ (factor a b h y-factor a b h x)*(y-x) := by
  have hp : 0 < a := by linarith
  have hq : 0 < b := by linarith
  have hg : 0 < b-x := by linarith [hx.2]
  have hf : 0 < b-y := by linarith [hy.2]
  have hw : 0 < a+b-h := by linarith
  have hz : 0 < a-h+x := by linarith [hx.1]
  rw [ratioForm ha hb hh hx.2,ratioForm ha hb hh hy.2]
  unfold slopeAt
  refine ⟨by positivity,by positivity,?_,?_⟩
  · field_simp
    linarith only [mul_nonneg hw.le (sq_nonneg (y-x))]
  · field_simp
    linarith only [mul_nonneg (mul_pos hq hw).le (sq_nonneg (y-x))]

theorem quadraticTangent {m u h : ℕ} (lo : h+2 ≤ u) (hi : h+2+u ≤ m)
    {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) h) (hy : y ∈ Set.Icc (0:ℝ) h) :
    let f := patternRatio m u h
    0 < deriv f x ∧ f x + deriv f x*(y-x) ≤ f y := by
  let a := (m:ℝ)-u
  let b := (u:ℝ)+1
  have hl : (h:ℝ)+2 ≤ u := by exact_mod_cast lo
  have hu : (h:ℝ)+2+u ≤ m := by exact_mod_cast hi
  have h₀ : (h:ℝ) < a := by unfold a;linarith
  have h₁ : (h:ℝ) < a-1 := by linarith [show a = (m:ℝ)-u from rfl]
  have hb : (h:ℝ) < b := by unfold b;linarith
  have hc : (h:ℝ) < b+1 := by linarith
  have hz := Nat.cast_nonneg (α:=ℝ) h
  let F := factor a b h
  let G := factor (a-1) (b+1) h
  have he : patternRatio m u h = fun t => F t*G t := by
    funext t
    simp [patternRatio,prod_range_succ,F,G,factor,a,b,div_mul_div_comm]
  have hd := (ratioSlope h₀ hb hz hx.2).mul (ratioSlope h₁ hc hz hx.2)
  obtain ⟨p,q,r,s⟩ := ratioSupport h₀ hb hz hx hy
  obtain ⟨p',q',r',s'⟩ := ratioSupport h₁ hc hz hx hy
  have cross : 0 ≤ (F y-F x)*(G y-G x) := by
    rcases lt_trichotomy x y with l|l|l
    · exact mul_nonneg (nonneg_of_mul_nonneg_left s (sub_pos.mpr l))
        (nonneg_of_mul_nonneg_left s' (sub_pos.mpr l))
    · rw [l];simp
    · have neg := sub_neg.mpr l
      exact mul_nonneg_of_nonpos_of_nonpos
        (nonpos_of_mul_nonneg_left s neg) (nonpos_of_mul_nonneg_left s' neg)
  dsimp only
  rw [he]
  change 0 < deriv (fun t => F t*G t) x ∧ _
  have hder : deriv (fun t => F t*G t) x =
      slopeAt a b h x*G x+F x*slopeAt (a-1) (b+1) h x := hd.deriv
  rw [hder]
  constructor
  · exact add_pos (mul_pos q p') (mul_pos p q')
  · unfold F G at cross ⊢
    linarith only [cross,mul_le_mul_of_nonneg_left r p'.le,mul_le_mul_of_nonneg_left r' p.le]

theorem tangentLoss {m u h : ℕ} (lo : h+2 ≤ u) (hi : h+2+u ≤ m)
    {α : Type} (patterns : Finset α) (x : α → ℝ)
    (hx : ∀ i ∈ patterns, x i ∈ Set.Icc (0:ℝ) h)
    (mass : α → ℝ) (nn : ∀ i ∈ patterns, 0 ≤ mass i)
    (unit : ∑ i ∈ patterns, mass i ≤ 1)
    {θ bias E : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) (he : 0 ≤ E)
    (cap : |patternRatio m u h (h*θ)-1| ≤ E)
    (moment : -(θ*(1-θ))*bias ≤ ∑ i ∈ patterns, mass i*(x i-h*θ)) :
    (∑ i ∈ patterns, mass i)-(∑ i ∈ patterns, mass i*patternRatio m u h (x i)) ≤
      E+deriv (patternRatio m u h) (h*θ)*θ*(1-θ)*bias := by
  let f := patternRatio m u h
  let c := h*θ
  have hc : c ∈ Set.Icc (0:ℝ) h :=
    ⟨mul_nonneg (by positivity) hθ.1,mul_le_of_le_one_right (by positivity) hθ.2⟩
  have hd : 0 < deriv f c := (quadraticTangent lo hi hc hc).1
  have h₁ : 1-E ≤ f c := by
    have g : |f c-1| ≤ E := cap
    linarith [(abs_le.mp g).1]
  have ht : ∑ i ∈ patterns, ((1-E)*mass i+deriv f c*(mass i*(x i-c))) ≤
      ∑ i ∈ patterns, mass i*f (x i) := by
    apply sum_le_sum
    intro i hi'
    have hy : f c+deriv f c*(x i-c) ≤ f (x i) := (quadraticTangent lo hi hc (hx i hi')).2
    linarith only [mul_le_mul_of_nonneg_left hy (nn i hi'),mul_le_mul_of_nonneg_left h₁ (nn i hi')]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at ht
  have h₂ : -(θ*(1-θ))*bias ≤ ∑ i ∈ patterns, mass i*(x i-c) := moment
  change _ - (∑ i ∈ patterns, mass i*f (x i)) ≤ E+deriv f c*θ*(1-θ)*bias
  linarith only [ht,mul_le_mul_of_nonneg_left h₂ hd.le,mul_le_mul_of_nonneg_left unit he]
