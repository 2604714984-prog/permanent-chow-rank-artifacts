module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace PermR107Core.Shift
open Finset
open scoped MatrixOrder

/-! Appendix B. The variables l, w represent λ and ω_s. The cutoff is tested
as l*b ≤ 1, so the zero eigenvalue never leads to an inverse in W. -/

def W (l b : ℝ) := if l*b ≤ 1 then l else 1 / b
def G (l b : ℝ) := W l b * b
def U (l b : ℝ) := W l b / l
def penalty (l g w : ℝ) := g + (l-1)*w
def cutoff (l g w : ℝ) := penalty l g w / (l*(w-g))
def rem (l g w b : ℝ) := if w ≤ g then 0 else (w-g)*max (b-cutoff l g w) 0 / b

theorem cutoff_gt_one {l g w : ℝ} (hl : 1 < l) (hw : g < w) (hs : w < (1+l)*g) :
    1 < cutoff l g w := by
  unfold cutoff penalty
  have : 0 < l*(w-g) := mul_pos (by linarith) (sub_pos.mpr hw)
  rw [lt_div_iff₀ this]
  linarith

theorem rem_nonneg {l g w b : ℝ} (hb : 0 ≤ b) : 0 ≤ rem l g w b := by
  unfold rem
  split
  · exact le_rfl
  · have : 0 ≤ w-g := by linarith
    exact div_nonneg (mul_nonneg this (le_max_right _ _)) hb

theorem clipped {l b : ℝ} (hl : 1 < l) (hb : 0 ≤ b) :
    0 ≤ G l b ∧ G l b ≤ 1 ∧ 0 ≤ U l b ∧ U l b ≤ 1 ∧
      (1-G l b)*U l b = 1-G l b := by
  have hl0 : 0 < l := by linarith
  unfold G U W
  split
  · rw [div_self hl0.ne']
    exact ⟨mul_nonneg hl0.le hb, by assumption, zero_le_one, le_rfl, mul_one _⟩
  · have hb' : 0 < b := hb.lt_of_ne (by rintro rfl; simp_all)
    rw [one_div, inv_mul_cancel₀ hb'.ne']
    refine ⟨zero_le_one, le_rfl, by positivity, ?_, by ring⟩
    rw [div_le_iff₀ hl0, one_mul, inv_le_iff_one_le_mul₀ hb']
    nlinarith

def shiftLeft (l g w b : ℝ) := w * G l b * W l b * (b-1) - g
def shiftRight (l g w b : ℝ) :=
  -penalty l g w * U l b ^ 2 + (l-1)*w*(1-G l b)^2 + rem l g w b

/-- (H), including the clipped and inverse branches. -/
theorem noncommutative_spectral_shift {l g w b : ℝ}
    (hl : 1 < l) (hl' : l ≤ 2) (hg : 0 < g) (hw : 0 ≤ w)
    (_hs : g < w → w < (1+l)*g) (hb : 0 ≤ b) :
    shiftLeft l g w b ≤ shiftRight l g w b := by
  have hl0 : 0 < l := by linarith
  have hp : 0 < penalty l g w := by
    unfold penalty
    exact add_pos_of_pos_of_nonneg hg (mul_nonneg (by linarith) hw)
  unfold shiftLeft shiftRight
  by_cases h : l*b ≤ 1
  · unfold G U W
    rw [ite_eq_left h, div_self hl0.ne']
    unfold penalty
    have h0 := mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hl'))
      (mul_nonneg (mul_nonneg hl0.le hb) (sub_nonneg.mpr h))
    linarith only [h0, rem_nonneg (l:=l) (g:=g) (w:=w) hb]
  have hb' : 0 < b := hb.lt_of_ne (by rintro rfl; simp at h)
  have hG : G l b = 1 := by simp [G,W,h,hb'.ne']
  have hU : U l b = 1 / (l*b) := by
    simp only [U,W,ite_eq_right h]
    field_simp
  have hiz : 0 ≤ 1 - U l b := sub_nonneg.mpr (clipped hl hb).2.2.2.1
  have hident : w * G l b * W l b * (b-1) - g -
      (-penalty l g w * U l b ^ 2 + (l-1)*w*(1-G l b)^2) =
      (1-U l b)*((w-g)-penalty l g w*U l b) := by
    rw [hG,hU]
    simp only [W,ite_eq_right h,penalty]
    field_simp
    ring
  rw [← sub_le_iff_le_add', hident]
  by_cases hgw : w ≤ g
  · rw [rem,ite_eq_left hgw]
    exact mul_nonpos_of_nonneg_of_nonpos hiz
      (sub_nonpos.mpr (le_trans (sub_nonpos.mpr hgw)
        (mul_nonneg hp.le (clipped hl hb).2.2.1)))
  have hgw' := lt_of_not_ge hgw
  have hid : w-g-penalty l g w * U l b = (w-g)*(b-cutoff l g w)/b := by
    rw [hU,cutoff]
    have : 0 < w-g := by linarith
    field_simp
  rw [hid]
  have hd : (w-g)*(b-cutoff l g w)/b ≤ rem l g w b := by
    rw [rem,ite_eq_right hgw]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hgw'.le)) hb
  calc
    _ ≤ (1-U l b)*rem l g w b := mul_le_mul_of_nonneg_left hd hiz
    _ ≤ rem l g w b := mul_le_of_le_one_left (rem_nonneg hb)
      (sub_le_self _ (clipped hl hb).2.2.1)


section Matrices
open Matrix
open scoped ComplexOrder
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- The Löwner version of (H). A compression T can be arbitrary, in
particular it need not commute with B. The expression inside cfc is the
whole scalar side of the inequality. -/
theorem shift_cfc {l g w σ : ℝ}
    (hl : 1 < l) (hl' : l ≤ 2) (hg : 0 < g) (hw : 0 ≤ w) (_hσ : w ≤ σ)
    (hs : g < w → w < (1+l)*g)
    {B : Matrix ι ι 𝕜} (hB : B.PosSemidef) (T : Matrix ι ι 𝕜) :
    T * cfc (shiftLeft l g w) B * Tᴴ ≤ T * cfc (shiftRight l g w) B * Tᴴ := by
  have hf : (spectrum ℝ B).Finite := by
    rw [hB.1.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  have he : cfc (shiftLeft l g w) B ≤ cfc (shiftRight l g w) B := by
    refine cfc_mono ?_ (hf.continuousOn _) (hf.continuousOn _)
    intro b hb
    rw [hB.1.spectrum_real_eq_range_eigenvalues] at hb
    obtain ⟨i,rfl⟩ := hb
    exact noncommutative_spectral_shift hl hl' hg hw hs (hB.eigenvalues_nonneg i)
  rw [Matrix.le_iff] at he ⊢
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using he.mul_mul_conjTranspose_same T

theorem trace_spectral_power {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) (k : ℕ) :
    RCLike.re (H^k).trace = ∑ i, hH.eigenvalues i ^ k := by
  conv_lhs => rw [hH.spectral_theorem]
  rw [← map_pow, diagonal_pow, Unitary.conjStarAlgAut_apply,trace_mul_cycle,
    Unitary.star_mul_self_of_mem (SetLike.coe_mem _),one_mul,trace_diagonal]
  simp only [map_sum,Pi.pow_apply,Function.comp_apply,← RCLike.ofReal_pow,RCLike.ofReal_re]

/-- (107-8) directly for Hermitian matrices over ℝ or ℂ, with unnormalized trace. -/
theorem fourth_trace_coupling {H : Matrix ι ι 𝕜} (hH : H.IsHermitian)
    {θ L : ℝ} (hlo : algebraMap ℝ _ (-θ) ≤ H) (hhi : H ≤ algebraMap ℝ _ L) :
    RCLike.re (H^4).trace ≤ (L-θ)*RCLike.re (H^3).trace + L*θ*RCLike.re (H^2).trace := by
  simp only [trace_spectral_power hH,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hmem := hH.eigenvalues_mem_spectrum_real i
  have h₁ := (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hlo _ hmem
  have h₂ := (le_algebraMap_iff_spectrum_le hH.isSelfAdjoint).mp hhi _ hmem
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂))
    (sq_nonneg (hH.eigenvalues i))]
end Matrices

/-- The precise reduction of (107-7) in the presence of (107-8). C is c_H²,
T is Tr(H³), F is Tr(H⁴) and Z is the negative correction U_H - 2D_H. -/
theorem couple_walks {p q g θ L C T F Z v m₃ m₄ : ℝ}
    (hp : 0 < p) (hq : 0 ≤ q) (hz : Z ≤ 0)
    (htrace : F ≤ (L-θ)*T + L*θ*C)
    (hv : v = p*g^2*C) (h₃ : m₃ = -p*g^3*T)
    (h₄ : m₄ = g^4*(3*q*C^2+(p+2*q)*F+8*q*Z)) :
    m₄ - v^2 ≤ (3*q/p^2-1)*v^2 + (1+2*q/p)*g^2*L*θ*v -
        (1+2*q/p)*g*(L-θ)*m₃ := by
  rw [hv,h₃,h₄]
  calc
    _ ≤ g^4*(3*q*C^2+(p+2*q)*((L-θ)*T+L*θ*C)) - (p*g^2*C)^2 := by
      apply sub_le_sub _ le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [mul_le_mul_of_nonneg_left htrace (show 0 ≤ p+2*q by positivity),
        mul_nonpos_of_nonneg_of_nonpos hq hz]
    _ = _ := by field_simp; ring

/-- (107-9). The only analytic inputs are the coupled fourth moment and
the one-sided cubic bound. In particular the sign check uses 4*b - β. -/
theorem coupled_truncation {ι : Type*} [Fintype ι] (p x : ι → ℝ)
    {v A γ β κ b c : ℝ}
    (hm : ∑ i, p i = 1) (h₁ : ∑ i, p i*x i = 0)
    (h₂ : ∑ i, p i*x i^2 = v) (h₃ : ∑ i, p i*x i^3 ≤ κ*v)
    (h₄ : (∑ i, p i*x i^4) - v^2 ≤ A*v^2 + γ*v - β*(∑ i, p i*x i^3))
    (hc : β ≤ 4*b) :
    (∑ i, p i * (x i^2+2*b*x i-c)^2) ≤ A*v^2 + (v-c)^2 +
      (γ+4*b^2+(4*b-β)*κ)*v := by
  have he (i : ι) : p i*(x i^2+2*b*x i-c)^2 =
      p i*x i^4 + 4*b*(p i*x i^3) + (4*b^2-2*c)*(p i*x i^2) -
      4*b*c*(p i*x i) + c^2*p i := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,h₁,h₂,hm]
  linarith only [h₄,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hc)]


section Remainder

/-- Both cuts in (I) follow from a single secant inequality. It is enough
that z dominates b-c on the tail b > H, regardless of its sign elsewhere. -/
theorem tail_secant {δ b H c z : ℝ} (hd : 0 ≤ δ) (hH : 0 < H) (hc : c < H)
    (hz : H < b → b-c ≤ z) :
    δ*max (b-H) 0 / b ≤ δ/(4*H*(H-c))*z^2 := by
  have ht : 0 < H-c := sub_pos.mpr hc
  by_cases h : H < b
  · rw [max_eq_left (sub_nonneg.mpr h.le)]
    calc
      _ ≤ δ*(b-H)/H :=
        div_le_div_of_nonneg_left (mul_nonneg hd (sub_nonneg.mpr h.le)) hH h.le
      _ = δ/(4*H*(H-c))*(4*(H-c)*(b-H)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hz₂ := pow_le_pow_left₀ (show 0 ≤ b-c by linarith) (hz h) 2
        linarith only [hz₂,sq_nonneg (b+c-2*H)]
  · rw [max_eq_right (by linarith),mul_zero,zero_div]
    positivity

variable {ι : Type*} [Fintype ι]

theorem weighted_square_sum {p z t : ι → ℝ} (hp : ∀ i, 0 ≤ p i)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hz : (∑ i, p i * z i ^ 2) ≤ u^2)
    (ht : (∑ i, p i * t i ^ 2) ≤ v^2) :
    (∑ i, p i * (z i+t i)^2) ≤ (u+v)^2 := by
  have hcs : (∑ i, p i * z i * t i)^2 ≤ (u*v)^2 := by
    rw [mul_pow]
    refine le_trans (sum_sq_le_sum_mul_sum_of_sq_le_mul univ
      (f:=fun i => p i*z i^2) (g:=fun i => p i*t i^2)
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) ?_) ?_
    · intro i _
      exact le_of_eq (by ring)
    · exact mul_le_mul hz ht
        (sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (sq_nonneg _)
  have hcs' : (∑ i, p i*z i*t i) ≤ u*v := by
    simpa [Real.sqrt_sq (mul_nonneg hu hv)] using Real.le_sqrt_of_sq_le hcs
  have he (i : ι) : p i*(z i+t i)^2 = p i*z i^2 + p i*t i^2 + 2*(p i*z i*t i) := by ring
  simp only [he,sum_add_distrib,← mul_sum]
  linarith only [hz,ht,hcs']

/-- (I) for an arbitrary finite coupling of the two spectra. For matrices
use the squared overlaps of the B and X eigenbases divided by the dimension,
so the second squared distance is precisely the squared HS norm of Ξ.
This does not involve a joint eigenbasis or commutation. F is any fourth
moment cap, in particular (A₄+1)v_h²+H₄(g_q L_H)² v_h. -/
theorem remainder_trace {l g w v ν F : ℝ} (hl : 1 < l)
    (hw : g < w) (hs : w < (1+l)*g) (hν : 0 ≤ ν)
    (p b x : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hB : (∑ i, p i*(b i-1)^2) ≤ v+ν^2)
    (hΞ : (∑ i, p i*(b i-1+x i)^2) ≤ ν^2)
    (hX : (∑ i, p i*x i^4) ≤ F) :
    let H := cutoff l g w
    (∑ i, p i*rem l g w (b i)) ≤
      (w-g)/(4*H*(H-1))*min (v+ν^2) (2*(ν+Real.sqrt F/(2*(H-1)))^2) := by
  intro H
  have hH : 1 < H := cutoff_gt_one hl hw hs
  have hd : 0 < w-g := sub_pos.mpr hw
  have hH0 : 0 < H := by linarith
  have hH1 : 0 < H-1 := by linarith
  have hF : 0 ≤ F := le_trans (sum_nonneg fun i _ =>
    mul_nonneg (hp i) (by positivity)) hX
  let C := (w-g)/(4*H*(H-1))
  have hC : 0 ≤ C := by unfold C; positivity
  let D := 2*(H-1)
  have hD : 0 < D := by unfold D; positivity
  have ht : (∑ i, p i*(x i^2/D)^2) ≤ (Real.sqrt F/D)^2 := by
    simp only [div_pow, ← pow_mul, show 2*2 = (4:ℕ) by decide, ← mul_div_assoc,
      ← sum_div,Real.sq_sqrt hF]
    exact div_le_div_of_nonneg_right hX (sq_nonneg D)
  have hz := weighted_square_sum hp hν (div_nonneg (Real.sqrt_nonneg F) hD.le) hΞ ht
  have hsum {A : ℝ} {f : ι → ℝ} (hA : 0 ≤ A)
      (hf : ∀ i, rem l g w (b i) ≤ A*(f i)^2) {M : ℝ}
      (hm : (∑ i, p i * f i^2) ≤ M) :
      (∑ i, p i * rem l g w (b i)) ≤ A*M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm hA)
    rw [mul_sum]
    exact sum_le_sum fun i _ => by
      rw [mul_left_comm A]
      exact mul_le_mul_of_nonneg_left (hf i) (hp i)
  rw [mul_min_of_nonneg _ _ hC]
  refine le_min (hsum hC ?_ hB) ?_
  · intro i
    rw [rem,ite_eq_right (not_le.mpr hw)]
    exact tail_secant hd.le hH0 hH (fun _ => le_rfl)
  · rw [← mul_assoc]
    refine hsum (mul_nonneg hC (by norm_num : (0:ℝ) ≤ 2)) ?_ hz
    intro i
    rw [rem,ite_eq_right (not_le.mpr hw)]
    have hcut : C*2 = (w-g)/(4*H*(H-(1+H)/2)) := by
      unfold C
      rw [show H-(1+H)/2 = (H-1)/2 by ring]
      field_simp
    rw [hcut]
    apply tail_secant hd.le hH0 (by linarith)
    intro _
    rw [← sub_le_iff_le_add',le_div_iff₀ hD]
    unfold D
    linarith only [sq_nonneg (x i+(H-1))]
end Remainder


section Center
variable {ι : Type*} [Fintype ι]

/-- (K) in the spectral basis of B. p is the trace weight; q consists of
diagonal entries of a test contraction. No off-diagonal data are discarded
in these traces since all other factors are functions of B. -/
theorem two_mean_centering {l η : ℝ} (hl : 1 < l)
    (p q b : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (hb : ∀ i, 0 ≤ b i) (hη : (∑ i, p i * (1-G l (b i))^2) ≤ η) :
    let y := ∑ i, p i*q i*U l (b i)^2
    let y₁ := ∑ i, p i*q i*G l (b i)*U l (b i)
    let z := ∑ i, p i*q i*(1-G l (b i))
    y - z ≤ y₁ ∧ y - Real.sqrt (y*η) ≤ y - z := by
  intro y y₁ z
  have hq0 i := mul_nonneg (hp i) (hq i).1
  constructor
  · unfold y z y₁
    rw [← sum_sub_distrib]
    apply sum_le_sum
    intro i _
    obtain ⟨_,_,hu,hu',he⟩ := clipped hl (hb i)
    linarith only [congrArg (fun t => p i*q i*t) he,
      mul_nonneg (hq0 i) (mul_nonneg hu (sub_nonneg.mpr hu'))]
  · apply sub_le_sub_left
    apply Real.le_sqrt_of_sq_le
    have hy : 0 ≤ y := sum_nonneg fun i _ => mul_nonneg (hq0 i) (sq_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left hη hy)
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hq0 i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => by
        obtain ⟨_,_,_,_,he⟩ := clipped hl (hb i)
        calc
          _ = p i*q i*U l (b i)^2*(p i*q i*(1-G l (b i))^2) := by
            conv_lhs => rw [← he]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hp i) (hq i).2) (sq_nonneg _))
            (mul_nonneg (hq0 i) (sq_nonneg _)))

theorem positive_part_refund {A B u : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hu : 0 < u) (hu' : u < 1) :
    u*A^2 - u*B^2/(1-u) ≤ (max (A-B) 0)^2 := by
  rw [sub_le_comm,le_div_iff₀ (by linarith : 0 < 1-u)]
  rcases le_total B A with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg ((1-u)*A-B)]
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA h 2) hu.le,
      sq_nonneg (u*A)]

/-- One reusable centering calculation. Set (offset,a,t)=(r*y/(1+r),1/(1+r),1)
for the paired-test refund and (0,1,1/λ) for the rectangular refund. -/
theorem centered_norm_refund {y y₁ η offset a t u r : ℝ}
    (hy : 0 ≤ y) (hη : 0 ≤ η) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hu : 0 < u) (hu' : u < 1) (hoff : y-offset = a*y)
    (hK : y-Real.sqrt (y*η) ≤ y₁) :
    y-r*y^2-t*(y₁-offset)^2 ≤ (1+t*u/(1-u)*η)*y-(r+t*u*a^2)*y^2 := by
  have h := positive_part_refund (mul_nonneg ha hy) (Real.sqrt_nonneg (y*η)) hu hu'
  have h' : u*(a*y)^2-u*(Real.sqrt (y*η))^2/(1-u) ≤ (y₁-offset)^2 := by
    apply h.trans
    rw [← sq_abs (y₁-offset)]
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le
      (le_trans (by linarith : a*y-Real.sqrt (y*η) ≤ y₁-offset)
        (le_abs_self _)) (abs_nonneg _)) 2
  rw [Real.sq_sqrt (mul_nonneg hy hη)] at h'
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [mul_le_mul_of_nonneg_left h' ht]

def shiftHeight (l w : ℝ) := (2-l)*w/(2*(1+w))

/-- Segment 5 uses the raised cutoff only for the positive part charge. -/
theorem shifted_threshold {l w s b : ℝ} (hw : 0 ≤ w) (h : l*b ≤ 1) :
    let z := 1-G l b
    z^2 + w*G l b*W l b*(b-1) - s ≤
      -s-(l-1)*w+(1+w)*max (z-shiftHeight l w) 0 ^ 2 := by
  intro z
  have hd : 0 < 1+w := by linarith
  have hh : 2*(1+w)*shiftHeight l w = (2-l)*w := by
    unfold shiftHeight
    field_simp
  have he : z^2 + w*G l b*W l b*(b-1) - s =
      -s-(l-1)*w+(1+w)*z^2-(2-l)*w*z := by
    simp only [z,G,W,ite_eq_left h]
    ring
  rw [he,← hh]
  by_cases hz : shiftHeight l w ≤ z
  · rw [max_eq_left (sub_nonneg.mpr hz)]
    linarith only [mul_nonneg hd.le (sq_nonneg (shiftHeight l w))]
  · rw [max_eq_right (by linarith)]
    have hz0 : 0 ≤ z := by simp [z,G,W,h]
    linarith only [mul_nonneg (mul_nonneg hd.le hz0)
      (show 0 ≤ 2*shiftHeight l w-z by linarith)]

theorem shifted_threshold_identity {l w b : ℝ} (hl : 1 < l) (h : l*b ≤ 1) :
    max (1-G l b-shiftHeight l w) 0 =
    l*max (1-b-(1-1/l+shiftHeight l w/l)) 0 := by
  have hl0 : 0 < l := by linarith
  rw [mul_max_of_nonneg _ _ hl0.le,mul_zero]
  simp only [G,W,ite_eq_left h]
  congr 1
  field_simp
  ring
end Center


/-- Weighted maximization core. The sign of z need not be controlled. -/
theorem maximize_quadratic {p A B y z : ℝ} (hp : 0 < p) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hy : 0 ≤ y) (hz : z^2 ≤ A^2*y-A*B*y^2) :
    z-p*y ≤ A^2/(2*(p+Real.sqrt (p^2+A*B))) := by
  let d := Real.sqrt (p^2+A*B)
  let q := A^2/(2*(p+d))
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hq : 0 ≤ q := by unfold q; positivity
  have hd2 : d^2 = p^2+A*B := Real.sq_sqrt (by positivity)
  have he : 2*q*(p+d) = A^2 := by unfold q; field_simp
  have h : z^2 ≤ (p*y+q)^2 := by
    linarith only [hz,sq_nonneg (d*y-q),congrArg (fun u => u*y^2) hd2,
      congrArg (fun u => u*y) he]
  have h' := Real.le_sqrt_of_sq_le h
  rw [Real.sqrt_sq (by positivity : 0 ≤ p*y+q)] at h'
  change z-p*y ≤ q
  linarith

/-- (M) with the two rounded coefficients A₀, A₁. -/
theorem weighted_maximization {p y A₀ A₁ χ₀ χ₁ : ℝ} (hp : 0 < p)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (ha : 0 ≤ A₀) (hb : 0 ≤ A₁)
    (hc : χ₀ ∈ Set.Icc (0:ℝ) 1) (hd : χ₁ ∈ Set.Icc (0:ℝ) 1) :
    A₀*Real.sqrt (y-χ₀*y^2) + A₁*Real.sqrt (y-χ₁*y^2) - p*y ≤
      (A₀+A₁)^2/(2*(p+Real.sqrt (p^2+(A₀+A₁)*(A₀*χ₀+A₁*χ₁)))) := by
  have hrad {χ : ℝ} (h : χ ≤ 1) : 0 ≤ y-χ*y^2 := by
    nlinarith [hy.1,hy.2,mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  have ha' := Real.sq_sqrt (hrad hc.2)
  have hb' := Real.sq_sqrt (hrad hd.2)
  apply maximize_quadratic hp (add_nonneg ha hb)
    (add_nonneg (mul_nonneg ha hc.1) (mul_nonneg hb hd.1)) hy.1
  calc
    _ ≤ (A₀+A₁)*(A₀*(Real.sqrt (y-χ₀*y^2))^2+A₁*(Real.sqrt (y-χ₁*y^2))^2) := by
      linarith only [mul_nonneg (mul_nonneg ha hb)
        (sq_nonneg (Real.sqrt (y-χ₀*y^2) - Real.sqrt (y-χ₁*y^2)))]
    _ = _ := by rw [ha',hb']; ring

theorem rounded_weight {C d h A y : ℝ} (_hC : 0 ≤ C) (hd : 0 < d)
    (hA : C*Real.sqrt d ≤ A) :
    C*Real.sqrt (d*y-h*y^2) ≤ A*Real.sqrt (y-(h/d)*y^2) := by
  rw [show d*y-h*y^2 = d*(y-(h/d)*y^2) by field_simp,
    Real.sqrt_mul hd.le,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hA (Real.sqrt_nonneg _)

theorem weighted_maximization_full {p y A₀ A₁ d₀ d₁ h₀ h₁ C₀ C₁ : ℝ}
    (hp : 0 < p) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hc : 0 ≤ C₀) (he : 0 ≤ C₁) (hd : 0 < d₀) (hD : 0 < d₁)
    (ha : C₀*Real.sqrt d₀ ≤ A₀) (hb : C₁*Real.sqrt d₁ ≤ A₁)
    (hu : h₀/d₀ ∈ Set.Icc (0:ℝ) 1) (hv : h₁/d₁ ∈ Set.Icc (0:ℝ) 1) :
    C₀*Real.sqrt (d₀*y-h₀*y^2) + C₁*Real.sqrt (d₁*y-h₁*y^2) - p*y ≤
      (A₀+A₁)^2/(2*(p+Real.sqrt (p^2+(A₀+A₁)*(A₀*(h₀/d₀)+A₁*(h₁/d₁))))) := by
  apply le_trans _ (weighted_maximization hp hy
    ((mul_nonneg hc (Real.sqrt_nonneg _)).trans ha)
    ((mul_nonneg he (Real.sqrt_nonneg _)).trans hb) hu hv)
  exact sub_le_sub (add_le_add (rounded_weight hc hd ha) (rounded_weight he hD hb)) le_rfl


section Skew
variable {ι : Type*} [Fintype ι]

/-- (skew1), from the eigenvalues with multiplicity. -/
theorem skewness_one {n θ C : ℝ} (x : ι → ℝ) (hn : (Fintype.card ι : ℝ) = n)
    (hn0 : 0 < n) (ht : 0 < θ) (hc : 0 < C)
    (hx : ∀ i, -θ ≤ x i) (h₁ : ∑ i, x i = 0) (h₂ : ∑ i, x i^2 = C) :
    -(∑ i, x i^3)/C ≤ θ-C/(n*θ) := by
  let a := C/(n*θ)
  have he : n*θ*a = C := by unfold a; field_simp
  have hz : 0 ≤ ∑ i, (x i+θ)*(x i-a)^2 :=
    sum_nonneg fun i _ => mul_nonneg (by linarith [hx i]) (sq_nonneg _)
  have hpoly (i : ι) : (x i+θ)*(x i-a)^2 =
      x i^3+(θ-2*a)*x i^2+(a^2-2*a*θ)*x i+θ*a^2 := by ring
  simp only [hpoly,sum_add_distrib,← mul_sum,h₁,h₂,sum_const,card_univ,nsmul_eq_mul,hn] at hz
  rw [div_le_iff₀ hc]
  change _ ≤ (θ-a)*C
  linarith only [hz,congrArg (fun z => z*a) he]

open Matrix in
theorem skewness_one_matrix {𝕜 : Type*} [RCLike 𝕜] [DecidableEq ι]
    [Nonempty ι] {H : Matrix ι ι 𝕜} (hH : H.IsHermitian) {θ : ℝ}
    (ht : 0 < θ) (hlo : algebraMap ℝ _ (-θ) ≤ H)
    (h₁ : H.trace = 0) (hc : 0 < RCLike.re (H^2).trace) :
    -RCLike.re (H^3).trace / RCLike.re (H^2).trace ≤
      θ - RCLike.re (H^2).trace/((Fintype.card ι : ℝ)*θ) := by
  rw [trace_spectral_power hH 3]
  refine skewness_one hH.eigenvalues rfl (by positivity) ht hc ?_ ?_
    (trace_spectral_power hH 2).symm
  · exact fun i => (algebraMap_le_iff_le_spectrum hH.isSelfAdjoint).mp hlo _
      (hH.eigenvalues_mem_spectrum_real i)
  · simpa [h₁] using (trace_spectral_power hH 1).symm

/-- Real symmetric-square data in the eigenbasis of H. The row conditions
are the diagonal marginal relations (with K₀ bounded by θ).
Only these data, not an assumed skewness or norm estimate, are inputs. -/
structure SymSquare (ι : Type*) [Fintype ι] [DecidableEq ι]
    (A : ι × ι → ℝ) (x : ι → ℝ) (n d θ C : ℝ) : Prop where
  card : (Fintype.card ι : ℝ) = n
  npos : 0 < n
  dpos : 0 < d
  cpos : 0 < C
  symm : ∀ i j, A (i,j) = A (j,i)
  nonneg : ∀ ij, 0 ≤ A ij
  cap : ∀ i j, A (i,j) ≤ 1 + if i = j then 1 else 0
  total : ∑ ij, A ij = 2*d
  tr : ∑ i, x i = 0
  hs : ∑ i, x i^2 = C
  row : ∀ i, (∑ j, A (i,j)) ≤ θ+x i
  pair : (∑ i, (∑ j, A (i,j))*x i) = C

def cross (A : ι × ι → ℝ) (x : ι → ℝ) := ∑ ij, A ij * (x ij.1 * x ij.2)

variable [DecidableEq ι] {A : ι × ι → ℝ} {x : ι → ℝ} {n d θ C : ℝ}
variable (S : SymSquare ι A x n d θ C)
include S

theorem SymSquare.rows (f : ι → ℝ) :
    (∑ ij, A ij * (f ij.1+f ij.2)) = 2 * ∑ i, (∑ j, A (i,j))*f i := by
  have h1 : (∑ ij, A ij*f ij.1) = ∑ i, (∑ j, A (i,j))*f i := by
    rw [Fintype.sum_prod_type]
    simp only [sum_mul]
  have h2 : (∑ ij, A ij*f ij.2) = ∑ i, (∑ j, A (i,j))*f i := by
    rw [Fintype.sum_prod_type,sum_comm]
    simp only [sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [S.symm]
  simp only [mul_add,sum_add_distrib,h1,h2,two_mul]

theorem SymSquare.frobenius :
    (∑ ij, A ij ^ 2) ≤ 2*d+2*n := by
  have h : (∑ ij : ι × ι, if ij.1 = ij.2 then (2:ℝ) else 0) = 2*n := by
    rw [Fintype.sum_prod_type]
    simp [S.card,mul_comm]
  rw [← S.total,← h,← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨i,j⟩ _
  have hu := S.cap i j
  have hl := S.nonneg (i,j)
  by_cases hij : i = j <;> simp [hij] at hu hl ⊢ <;> nlinarith

/-- Weighted Cauchy–Schwarz for the symmetric-square embedding, proved
by expanding the weighted square centered at C/d. -/
theorem SymSquare.cubic :
    C^2/d ≤ (∑ i, x i^3) + θ*C + cross A x := by
  let t := C/d
  have ht : t*d = C := by unfold t; field_simp [S.dpos.ne']
  have hlin := S.rows x
  rw [S.pair] at hlin
  have hquad : (∑ ij, A ij*(x ij.1^2+x ij.2^2)) ≤ 2*((∑ i, x i^3)+θ*C) := by
    rw [S.rows (fun i => x i^2),← S.hs,mul_sum _ _ θ,← sum_add_distrib]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact sum_le_sum fun i _ => by
      linarith only [mul_le_mul_of_nonneg_right (S.row i) (sq_nonneg (x i))]
  have hz : 0 ≤ ∑ ij, A ij * (x ij.1+x ij.2-t)^2 :=
    sum_nonneg fun ij _ => mul_nonneg (S.nonneg ij) (sq_nonneg _)
  have he (ij : ι × ι) : A ij * (x ij.1+x ij.2-t)^2 =
      A ij*(x ij.1^2+x ij.2^2) + 2*(A ij*(x ij.1*x ij.2)) -
        2*t*(A ij*(x ij.1+x ij.2)) + t^2*A ij := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,hlin,S.total] at hz
  rw [show C^2/d = C*t by unfold t; ring]
  unfold cross
  linarith only [hquad,hz,congrArg (fun z => t*z) ht]

/-- Orthogonal projection estimate with the constant and the two linear
components removed. The residual is tested against x ⊗ x. -/
theorem SymSquare.project :
    cross A x ≤ C*Real.sqrt (2*d+2*n-4*d^2/n^2-2*C/n) := by
  let r := 2*d/n^2
  let t := 1/n
  let R (ij : ι × ι) := A ij - r - t*(x ij.1+x ij.2)
  have hn := S.npos
  have hcard : (Fintype.card (ι × ι) : ℝ) = n^2 := by
    simp [Fintype.card_prod,S.card,pow_two]
  have hadd (f : ι → ℝ) : (∑ ij : ι × ι, (f ij.1+f ij.2)) = 2*n*∑ i, f i := by
    rw [Fintype.sum_prod_type]
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,S.card,← mul_sum]
    ring
  have hmul (f g : ι → ℝ) : (∑ ij : ι × ι, f ij.1*g ij.2) = (∑ i, f i)*(∑ i, g i) := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,← sum_mul]
  have hX : (∑ ij : ι × ι, (x ij.1*x ij.2)^2) = C^2 := by
    simp only [mul_pow,hmul (fun i => x i^2) (fun i => x i^2),S.hs]
    ring
  have hR : (∑ ij, R ij^2) ≤ 2*d+2*n-4*d^2/n^2-2*C/n := by
    have he (ij : ι × ι) : R ij^2 = A ij^2 + r^2 + t^2*(x ij.1^2+x ij.2^2) +
        (2*t^2)*(x ij.1*x ij.2) - 2*r*A ij -
        2*t*(A ij*(x ij.1+x ij.2)) + 2*r*t*(x ij.1+x ij.2) := by
      unfold R
      ring
    simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
      hcard,S.total,hmul x x,S.tr]
    have hlin := S.rows x
    rw [S.pair] at hlin
    have hsub : (∑ ij : ι × ι, x ij.1) + (∑ ij : ι × ι, x ij.2) = 0 := by
      rw [← sum_add_distrib,hadd x,S.tr,mul_zero]
    have hsub' : (∑ ij : ι × ι, x ij.1 ^ 2) + (∑ ij : ι × ι, x ij.2 ^ 2) = 2*n*C := by
      rw [← sum_add_distrib,hadd (fun i => x i^2),S.hs]
    rw [hlin,hsub,hsub']
    unfold r t
    have hf := S.frobenius
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ n^3 by positivity)]
  have hcross : (∑ ij, R ij*(x ij.1*x ij.2)) = cross A x := by
    have he (ij : ι × ι) : R ij*(x ij.1*x ij.2) =
        A ij*(x ij.1*x ij.2) - r*(x ij.1*x ij.2) -
        t*(x ij.1^2*x ij.2) - t*(x ij.1*x ij.2^2) := by unfold R; ring
    simp only [he,sum_sub_distrib,← mul_sum,hmul x x,hmul (fun i => x i^2) x,
      hmul x (fun i => x i^2),S.tr,mul_zero,zero_mul,sub_zero,cross]
  have hcs := sum_mul_sq_le_sq_mul_sq univ R (fun ij => x ij.1*x ij.2)
  rw [hcross,hX] at hcs
  have he := Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right hR (sq_nonneg C)))
  rw [mul_comm,Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq S.cpos.le] at he
  exact he

theorem SymSquare.skewness :
    -(∑ i, x i^3)/C ≤ min (θ-C/(n*θ))
        (θ-C/d+Real.sqrt (2*d+2*n-4*d^2/n^2-2*C/n)) := by
  have hrow i := sum_nonneg (s:=univ) fun j _ => S.nonneg (i,j)
  have hlo i : -θ ≤ x i := by linarith only [S.row i,hrow i]
  have hpos : 0 < θ := by
    have hsum := sum_le_sum (s:=univ) fun i _ => S.row i
    rw [← Fintype.sum_prod_type (fun ij : ι × ι => A ij)] at hsum
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,S.card,S.tr,S.total] at hsum
    exact pos_of_mul_pos_right (by linarith [S.dpos] : 0 < n*θ) S.npos.le
  refine le_min (skewness_one x S.card S.npos hpos S.cpos hlo S.tr S.hs) ?_
  rw [div_le_iff₀ S.cpos]
  have he := S.cubic
  have hp := S.project
  simp only [div_eq_mul_inv] at he hp ⊢
  linarith only [he,hp]



/-- Uniform rows improve the quadratic term by the diagonal/off-diagonal caps. -/
theorem SymSquare.uniform_cross (h : ∀ i, (∑ j, A (i,j)) = θ+x i) :
    cross A x ≤ (1-2*θ)*C+n*θ^2*(n+1-θ) := by
  let f (i : ι) := θ+x i
  have hf i : 0 ≤ f i := by
    unfold f
    rw [← h i]
    exact sum_nonneg fun j _ => S.nonneg (i,j)
  have hs : (∑ i, f i) = n*θ := by simp [f,sum_add_distrib,S.tr,S.card]
  have he : (∑ i, f i^2) = n*θ^2+C := by
    have he' i : f i^2 = θ^2+2*θ*x i+x i^2 := by unfold f; ring
    simp only [he',sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,S.card,S.tr,S.hs]
    ring
  have htot : 2*d = n*θ := by
    rw [← S.total,Fintype.sum_prod_type]
    simp only [h]
    exact hs
  have hA : (∑ ij, A ij*(f ij.1*f ij.2)) ≤ (n*θ)^2+(n*θ^2+C) := by
    have hcap (ij : ι × ι) : A ij*(f ij.1*f ij.2) ≤
        f ij.1*f ij.2+(if ij.1=ij.2 then f ij.1^2 else 0) := by
      apply le_trans (mul_le_mul_of_nonneg_right (S.cap ij.1 ij.2) (mul_nonneg (hf _) (hf _)))
      by_cases hij : ij.1 = ij.2 <;> simp [hij]
      nlinarith
    apply le_trans (sum_le_sum fun ij _ => hcap ij)
    rw [sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type]
    simp [← mul_sum,← sum_mul,hs,he]
    linarith only
  have hlin := S.rows x
  rw [S.pair] at hlin
  have hexp (ij : ι × ι) : A ij*(f ij.1*f ij.2) =
      A ij*(x ij.1*x ij.2)+θ*(A ij*(x ij.1+x ij.2))+θ^2*A ij := by
    unfold f
    ring
  simp only [hexp,sum_add_distrib,← mul_sum,hlin,S.total,htot] at hA
  unfold cross
  linarith only [hA]

/-- (G), retaining the stated cell lower endpoint Cₗ. -/
theorem SymSquare.uniform_skewness (h : ∀ i, (∑ j, A (i,j)) = θ+x i)
    {Cl : ℝ} (hCl : 0 < Cl) (hC : Cl ≤ C) :
    -(∑ i, x i^3)/C ≤ θ-Cl/d+1-2*θ+n*θ^2*(n+1-θ)/Cl := by
  have htot : n*θ ≤ n*(n+1) := by
    have hu (i : ι) : θ+x i ≤ n+1 := by
      rw [← h i]
      apply le_trans (sum_le_sum fun j _ => S.cap i j)
      simp [sum_add_distrib,S.card]
    simpa [sum_add_distrib,S.tr,S.card,mul_add] using sum_le_sum (s:=univ) fun i _ => hu i
  have hθ := le_of_mul_le_mul_left htot S.npos
  have hpos := mul_nonneg (mul_nonneg S.npos.le (sq_nonneg θ)) (sub_nonneg.mpr hθ)
  calc
    _ ≤ θ-C/d+1-2*θ+n*θ^2*(n+1-θ)/C := by
      rw [div_le_iff₀ S.cpos,add_mul,div_mul_cancel₀ _ S.cpos.ne']
      have he := S.cubic
      simp only [div_eq_mul_inv] at he ⊢
      linarith only [he,S.uniform_cross h]
    _ ≤ _ := by
      have h₁ := div_le_div_of_nonneg_right hC S.dpos.le
      have h₂ := div_le_div_of_nonneg_left hpos hCl hC
      linarith only [h₁,h₂]


/-- Grid version of (31–32a). a₀, a₊, h₀, Θ, u denote α₀, α₊, h₋, Θ, U
and B* is expanded as 1−2α₀. -/
theorem SymSquare.scaled_skewness {a₀ a₁ h₀ Θ u : ℝ} (ht : 0 < θ)
    (ha : 0 ≤ a₀) (ha₀ : a₀ ≤ d/n^2) (ha₁ : d/n^2 ≤ a₁)
    (hh : 0 ≤ h₀) (hh₀ : h₀ ≤ C/(d*n)) (hb : 0 ≤ 1-2*a₀-h₀)
    (hΘ : θ/n ≤ Θ) (hu : 1/n ≤ u) :
    -(∑ i, x i^3)/(n*C) ≤
      min (Θ-a₀*h₀/Θ) (Θ-h₀+Real.sqrt (2*(a₁*(1-2*a₀-h₀)+u))) := by
  have hd := S.dpos
  have hn := S.npos
  have hv : 0 < θ/n := div_pos ht hn
  let T := 2*d+2*n-4*d^2/n^2-2*C/n
  have he : T/n^2 = 2*(d/n^2*(1-2*(d/n^2)-C/(d*n))+1/n) := by
    unfold T
    field_simp
    ring
  have ha' : 0 ≤ d/n^2 := by positivity
  have hrad : T/n^2 ≤ 2*(a₁*(1-2*a₀-h₀)+u) := by
    rw [he]
    have h₁ := mul_le_mul_of_nonneg_left
      (show 1-2*(d/n^2)-C/(d*n) ≤ 1-2*a₀-h₀ by linarith) ha'
    have h₂ := mul_le_mul_of_nonneg_right ha₁ hb
    linarith only [h₁,h₂,hu]
  have hs := Real.sqrt_le_sqrt hrad
  rw [Real.sqrt_div' _ (sq_nonneg n),Real.sqrt_sq hn.le] at hs
  have hratio : a₀*h₀/Θ ≤ C/(n*θ)/n := by
    calc
      _ ≤ a₀*h₀/(θ/n) := div_le_div_of_nonneg_left (mul_nonneg ha hh) hv hΘ
      _ ≤ (d/n^2)*(C/(d*n))/(θ/n) := div_le_div_of_nonneg_right
        (mul_le_mul ha₀ hh₀ hh ha') hv.le
      _ = _ := by field_simp
  rw [mul_comm n C,div_mul_eq_div_div]
  apply le_trans (div_le_div_of_nonneg_right S.skewness hn.le)
  apply le_min
  · apply le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hn.le)
    rw [sub_div]
    linarith only [hΘ,hratio]
  · apply le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hn.le)
    rw [add_div,sub_div,← div_mul_eq_div_div]
    unfold T at hs
    linarith only [hΘ,hh₀,hs]

end Skew

section MatrixRemainder
open Matrix
open scoped ComplexOrder
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {B X : Matrix ι ι 𝕜}

/-- Normalized real trace, also for the complex field. -/
def τ (M : Matrix ι ι 𝕜) := RCLike.re M.trace / (Fintype.card ι : ℝ)

theorem τ_cfc (hB : B.IsHermitian) (f : ℝ → ℝ) :
    τ (cfc f B) = (∑ i, f (hB.eigenvalues i))/(Fintype.card ι : ℝ) := by
  unfold τ
  rw [hB.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,
    trace_mul_cycle,Unitary.star_mul_self_of_mem (SetLike.coe_mem _),one_mul,trace_diagonal]
  simp only [map_sum,Function.comp_apply,RCLike.ofReal_re]

theorem τ_sub_one_sq (hB : B.IsHermitian) :
    τ ((B-1)^2) = (∑ i, (hB.eigenvalues i-1)^2)/(Fintype.card ι : ℝ) := by
  have hdiag : B - 1 = Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary
      (diagonal (fun i => (RCLike.ofReal (hB.eigenvalues i - 1) : 𝕜))) := by
    conv_lhs => rw [hB.spectral_theorem]
    rw [← map_one (Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary),← map_sub]
    congr 1
    rw [← diagonal_one,diagonal_sub]
    simp
  unfold τ
  rw [hdiag,← map_pow,diagonal_pow,Unitary.conjStarAlgAut_apply,trace_mul_cycle,
    Unitary.star_mul_self_of_mem (SetLike.coe_mem _),one_mul,trace_diagonal]
  simp only [map_sum,Pi.pow_apply,← RCLike.ofReal_pow,RCLike.ofReal_re]

omit [DecidableEq ι] in
theorem norm_row (M : Matrix ι ι 𝕜) (i : ι) :
    RCLike.re ((M * star M) i i) = ∑ j, ‖M i j‖^2 := by
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,RCLike.star_def,
    RCLike.mul_conj,map_sum,← RCLike.ofReal_pow,RCLike.ofReal_re]

omit [DecidableEq ι] in
theorem norm_col (M : Matrix ι ι 𝕜) (j : ι) :
    RCLike.re ((star M * M) j j) = ∑ i, ‖M i j‖^2 := by
  simp only [Matrix.mul_apply,star_eq_conjTranspose,conjTranspose_apply,RCLike.star_def,
    RCLike.conj_mul,map_sum,← RCLike.ofReal_pow,RCLike.ofReal_re]

def overlap (D : ↥(unitaryGroup ι 𝕜)) (ij : ι × ι) :=
  ‖D.val ij.1 ij.2‖^2 / (Fintype.card ι : ℝ)

theorem overlap_left (D : ↥(unitaryGroup ι 𝕜)) (f : ι → ℝ) :
    (∑ ij, overlap D ij * f ij.1) = (∑ i, f i) / (Fintype.card ι : ℝ) := by
  rw [Fintype.sum_prod_type,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [overlap,← sum_mul,← sum_div,← norm_row,D.property.2,
    one_apply_eq,RCLike.one_re]
  ring

theorem overlap_right (D : ↥(unitaryGroup ι 𝕜)) (f : ι → ℝ) :
    (∑ ij, overlap D ij * f ij.2) = (∑ i, f i) / (Fintype.card ι : ℝ) := by
  rw [Fintype.sum_prod_type,sum_comm,sum_div]
  apply sum_congr rfl
  intro j _
  simp only [overlap,← sum_mul,← sum_div,← norm_col,D.property.1,
    one_apply_eq,RCLike.one_re]
  ring

theorem unitary_hs (P Q : ↥(unitaryGroup ι 𝕜)) (hB : B.IsHermitian) :
    τ (B^2) = (∑ ij : ι × ι, ‖(star P.val * B * Q.val) ij.1 ij.2‖^2) /
      (Fintype.card ι : ℝ) := by
  let T := star P.val * B * Q.val
  have hid : (T * star T).trace = (B^2).trace := by
    unfold T
    rw [star_mul,star_mul,star_star,hB.star_eq,← mul_assoc,
      mul_assoc (star P.val * B),Q.property.2,mul_one,← mul_assoc,
      trace_mul_cycle,← mul_assoc,P.property.2,one_mul,sq]
  unfold τ
  rw [← hid,Fintype.sum_prod_type]
  simp only [Matrix.trace,diag_apply,map_sum,norm_row,T]

theorem to_diagonal_left (hB : B.IsHermitian) :
    star hB.eigenvectorUnitary.val * B =
      diagonal (RCLike.ofReal ∘ hB.eigenvalues) * star hB.eigenvectorUnitary.val := by
  conv_lhs => rhs; rw [hB.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,← mul_assoc,← mul_assoc,
    hB.eigenvectorUnitary.property.1,one_mul]

theorem to_diagonal_right (hX : X.IsHermitian) :
    X * hX.eigenvectorUnitary.val =
      hX.eigenvectorUnitary.val * diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
  conv_lhs => lhs; rw [hX.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply,mul_assoc _ (star _),hX.eigenvectorUnitary.property.1,mul_one]

/-- Squared distance in two different eigenbases, with the exact overlap
probabilities. This proves the noncommuting step in (I). -/
theorem overlap_hs (hB : B.IsHermitian) (hX : X.IsHermitian) :
    let D := star hB.eigenvectorUnitary * hX.eigenvectorUnitary
    τ ((B-1+X)^2) = ∑ ij, overlap D ij *
      (hB.eigenvalues ij.1-1+hX.eigenvalues ij.2)^2 := by
  intro D
  let P := hB.eigenvectorUnitary
  let Q := hX.eigenvectorUnitary
  have hid : star P.val * (B-1+X) * Q.val =
      diagonal (RCLike.ofReal ∘ hB.eigenvalues) * D.val - D.val +
      D.val * diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
    change _ = _ * (star P.val * Q.val) - (star P.val * Q.val) +
      (star P.val * Q.val) * _
    rw [Matrix.mul_add,Matrix.mul_sub,mul_one,Matrix.add_mul,Matrix.sub_mul,
      to_diagonal_left hB,mul_assoc (diagonal _),mul_assoc (star P.val) X,
      to_diagonal_right hX,← mul_assoc (star P.val) Q.val]
  rw [unitary_hs P Q ((hB.sub isHermitian_one).add hX),hid,sum_div]
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  have entry (z : 𝕜) (a c : ℝ) :
      RCLike.ofReal a*z-z+z*RCLike.ofReal c = z*RCLike.ofReal (a-1+c) := by
    rw [RCLike.ofReal_add,RCLike.ofReal_sub,RCLike.ofReal_one]
    ring
  simp only [overlap,Matrix.add_apply,Matrix.sub_apply,diagonal_mul,mul_diagonal,
    Function.comp_apply,entry,norm_mul,RCLike.norm_ofReal,mul_pow,sq_abs]
  ring



/-- (I), for noncommuting real or complex Hermitian B and X. Since
B-I+X = -Ξ, hΞ bounds exactly τ(Ξ²); hF is the closed-walk input. -/
theorem remainder_trace_matrix (hB : B.IsHermitian) (hX : X.IsHermitian)
    {l g w v ν A₄ H₄ gq L : ℝ} (hl : 1 < l)
    (hw : g < w) (hs : w < (1+l)*g) (hν : 0 ≤ ν)
    (hv : τ ((B-1)^2) ≤ v+ν^2)
    (hΞ : τ ((B-1+X)^2) ≤ ν^2)
    (hF : τ (X^4) ≤ (A₄+1)*v^2+H₄*(gq*L)^2*v) :
    let H := cutoff l g w
    τ (cfc (rem l g w) B) ≤ (w-g)/(4*H*(H-1))*
      min (v+ν^2) (2*(ν+Real.sqrt ((A₄+1)*v^2+H₄*(gq*L)^2*v)/(2*(H-1)))^2) := by
  intro H
  let D := star hB.eigenvectorUnitary * hX.eigenvectorUnitary
  rw [τ_cfc hB,← overlap_left D]
  rw [τ_sub_one_sq hB,← overlap_left D] at hv
  rw [overlap_hs hB hX] at hΞ
  rw [τ,trace_spectral_power hX,← overlap_right D] at hF
  exact remainder_trace hl hw hs hν (overlap D)
    (fun ij => hB.eigenvalues ij.1) (fun ij => hX.eigenvalues ij.2)
    (fun ij => by unfold overlap; positivity) hv hΞ hF

end MatrixRemainder

section MatrixCenter
open Matrix
open scoped ComplexOrder
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {B P : Matrix ι ι 𝕜}

/-- Test-projector diagonal in the B eigenbasis. -/
def qdiag (hB : B.IsHermitian) (P : Matrix ι ι 𝕜) (i : ι) :=
  RCLike.re ((star hB.eigenvectorUnitary.val * P * hB.eigenvectorUnitary.val) i i)

theorem qdiag_bounds (hB : B.IsHermitian) (hp : 0 ≤ P) (hp' : P ≤ 1) (i : ι) :
    qdiag hB P i ∈ Set.Icc (0:ℝ) 1 := by
  let Q := hB.eigenvectorUnitary
  have h := hp.posSemidef.conjTranspose_mul_mul_same Q.val
  have h' := (Matrix.le_iff.mp hp').conjTranspose_mul_mul_same Q.val
  rw [← star_eq_conjTranspose,Matrix.mul_sub,mul_one,Matrix.sub_mul,Q.property.1] at h'
  constructor
  · exact (RCLike.nonneg_iff.mp (h.diag_nonneg (i:=i))).1
  · have hi := (RCLike.nonneg_iff.mp (h'.diag_nonneg (i:=i))).1
    rw [Matrix.sub_apply,one_apply_eq,map_sub,RCLike.one_re] at hi
    exact sub_nonneg.mp hi

theorem τ_test (hB : B.IsHermitian) (P : Matrix ι ι 𝕜) (f : ℝ → ℝ) :
    τ (P*cfc f B) = ∑ i, (1/(Fintype.card ι : ℝ))*qdiag hB P i*f (hB.eigenvalues i) := by
  unfold τ
  rw [hB.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_diagonal,Function.comp_apply,
    map_sum,RCLike.re_mul_ofReal,sum_div,qdiag]
  exact sum_congr rfl fun i _ => by ring

theorem cfc_product (hB : B.IsHermitian) (f g : ℝ → ℝ) :
    cfc f B * cfc g B = cfc (fun x => f x * g x) B := by
  simp only [hB.cfc_eq,Matrix.IsHermitian.cfc]
  rw [← map_mul,diagonal_mul_diagonal]
  simp [Function.comp_def]

theorem cfc_compl (hB : B.IsHermitian) (f : ℝ → ℝ) :
    1 - cfc f B = cfc (fun x => 1-f x) B := by
  rw [hB.cfc_eq,hB.cfc_eq,Matrix.IsHermitian.cfc,Matrix.IsHermitian.cfc,
    ← map_one (Unitary.conjStarAlgAut 𝕜 _ hB.eigenvectorUnitary),← map_sub]
  congr 1
  rw [← diagonal_one,diagonal_sub]
  simp

theorem τ_paired (hB : B.IsHermitian) (P : Matrix ι ι 𝕜) (f g : ℝ → ℝ) :
    τ (cfc f B * P * cfc g B) =
      ∑ i, (1/(Fintype.card ι : ℝ))*qdiag hB P i*f (hB.eigenvalues i)*g (hB.eigenvalues i) := by
  have he : τ (cfc f B * P * cfc g B) = τ (P*cfc (fun x => g x * f x) B) := by
    unfold τ
    rw [trace_mul_cycle,cfc_product hB,trace_mul_comm]
  rw [he,τ_test hB]
  exact sum_congr rfl fun i _ => by ring

/-- (K) with actual test contraction P and clipped CFC multipliers. -/
theorem two_mean_centering_matrix (hB : B.PosSemidef)
    (hp : 0 ≤ P) (hp' : P ≤ 1) {l η : ℝ} (hl : 1 < l)
    (hη : τ ((1-cfc (G l) B)^2) ≤ η) :
    let y := τ (cfc (U l) B * P * cfc (U l) B)
    let y₁ := τ (cfc (G l) B * P * cfc (U l) B)
    let z := τ (P * (1-cfc (G l) B))
    y - z ≤ y₁ ∧ y - Real.sqrt (y*η) ≤ y - z := by
  intro y y₁ z
  have he : (∑ i, (1/(Fintype.card ι : ℝ))*(1-G l (hB.1.eigenvalues i))^2) ≤ η := by
    rw [sq,cfc_compl hB.1,cfc_product hB.1,τ_cfc hB.1,sum_div] at hη
    refine le_trans (le_of_eq ?_) hη
    exact sum_congr rfl fun i _ => by ring
  have hr := two_mean_centering hl (fun _ => 1/(Fintype.card ι : ℝ))
    (qdiag hB.1 P) hB.1.eigenvalues (fun _ => by positivity)
    (qdiag_bounds hB.1 hp hp') hB.eigenvalues_nonneg he
  have hyy : y = ∑ i, 1/(Fintype.card ι : ℝ)*qdiag hB.1 P i*U l (hB.1.eigenvalues i)^2 := by
    unfold y
    rw [τ_paired hB.1]
    exact sum_congr rfl fun i _ => by ring
  rw [hyy]
  unfold y₁ z
  rw [τ_paired hB.1,cfc_compl hB.1,τ_test hB.1]
  exact hr

end MatrixCenter

section MatrixCoupling
open Matrix
open scoped ComplexOrder
variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
variable {X : Matrix ι ι 𝕜}

/-- Normalized moments and spectra with multiplicities. -/
theorem τ_power (hX : X.IsHermitian) (m : ℕ) :
    τ (X^m) = ∑ i, (1/(Fintype.card ι : ℝ))*hX.eigenvalues i^m := by
  rw [τ,trace_spectral_power hX,sum_div]
  exact sum_congr rfl fun i _ => by ring

theorem coupled_truncation_matrix [Nonempty ι] (hX : X.IsHermitian)
    {v A γ β K b c : ℝ} (h₁ : τ X = 0) (h₂ : τ (X^2) = v)
    (h₃ : τ (X^3) ≤ K*v)
    (h₄ : τ (X^4)-v^2 ≤ A*v^2 + γ*v - β*τ (X^3))
    (hc : β ≤ 4*b) :
    τ ((cfc (fun x => x^2+2*b*x-c) X)^2) ≤
      A*v^2 + (v-c)^2 + (γ+4*b^2+(4*b-β)*K)*v := by
  have hm : (∑ _ : ι, 1/(Fintype.card ι : ℝ)) = 1 := by
    rw [sum_const,card_univ,nsmul_eq_mul]
    field_simp
  have hx := τ_power hX 1
  simp only [pow_one,h₁] at hx
  rw [τ_power hX] at h₂ h₃
  rw [τ_power hX,τ_power hX] at h₄
  rw [sq,cfc_product hX,τ_cfc hX,sum_div]
  refine le_trans (le_of_eq ?_) (coupled_truncation _ hX.eigenvalues
    (c:=c) hm hx.symm h₂ h₃ h₄ hc)
  exact sum_congr rfl fun i _ => by ring

/-- From the walk identity directly to (107-9). No spectral fourth- or
third-moment relation between the two matrices is assumed beyond the
explicit one-swap and walk inputs. -/
theorem coupled_walk_truncation [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {H : Matrix κ κ 𝕜} (hH : H.IsHermitian) (hX : X.IsHermitian)
    {θ L C p q g v K b c Dₕ Uₕ : ℝ}
    (hlo : algebraMap ℝ _ (-θ) ≤ H) (hhi : H ≤ algebraMap ℝ _ L)
    (hp : 0 < p) (hq : 0 ≤ q) (hC : RCLike.re (H^2).trace = C)
    (h₁ : τ X = 0) (h₂ : τ (X^2) = v) (hv : v = p*g^2*C)
    (h₃ : τ (X^3) = -p*g^3*RCLike.re (H^3).trace)
    (h₄ : τ (X^4) = g^4*(3*q*C^2+(p+2*q)*RCLike.re (H^4).trace+8*q*(Uₕ-2*Dₕ)))
    (hU : Uₕ ≤ Dₕ) (hD : 0 ≤ Dₕ) (hK : τ (X^3) ≤ K*v)
    (hc : (1+2*q/p)*g*(L-θ) ≤ 4*b) :
    τ ((cfc (fun x => x^2+2*b*x-c) X)^2) ≤ (3*q/p^2-1)*v^2+(v-c)^2+
      ((1+2*q/p)*g^2*L*θ+4*b^2+(4*b-(1+2*q/p)*g*(L-θ))*K)*v := by
  have ht := fourth_trace_coupling hH hlo hhi
  rw [hC] at ht
  exact coupled_truncation_matrix hX h₁ h₂ hK
    (couple_walks hp hq (by linarith : Uₕ-2*Dₕ ≤ 0) ht hv h₃ h₄) hc

end MatrixCoupling

section UniformMatrix
open Matrix
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- A diagonal element on the pure-square direction contributes twice. -/
def symEntries (a : ι → ι → ℝ) (ij : ι × ι) :=
  if ij.1 = ij.2 then 2*a ij.1 ij.2 else a ij.1 ij.2

/-- (G) for the trace of H. The geometric input is the diagonal of the
projection in the induced symmetric basis, with the uniform row relation.
The total, covariance and all quadratic estimates are deduced here. -/
theorem uniform_skewness_matrix [Nonempty ι] {H : Matrix ι ι 𝕜}
    (hH : H.IsHermitian) (htr : H.trace = 0) {θ d Cl : ℝ}
    (hd : 0 < d) (hθ : (Fintype.card ι : ℝ)*θ = 2*d)
    (hCl : 0 < Cl) (hC : Cl ≤ RCLike.re (H^2).trace)
    (a : ι → ι → ℝ) (hs : ∀ i j, a i j = a j i)
    (ha : ∀ i j, a i j ∈ Set.Icc (0:ℝ) 1)
    (hrow : ∀ i, (∑ j, symEntries a (i,j)) = θ+hH.eigenvalues i) :
    -RCLike.re (H^3).trace / RCLike.re (H^2).trace ≤
      θ-Cl/d+1-2*θ+(Fintype.card ι : ℝ)*θ^2*((Fintype.card ι : ℝ)+1-θ)/Cl := by
  have h₁ : ∑ i, hH.eigenvalues i = 0 := by
    simpa [htr] using (trace_spectral_power hH 1).symm
  have h₂ := (trace_spectral_power hH 2).symm
  have S : SymSquare ι (symEntries a) hH.eigenvalues (Fintype.card ι : ℝ)
      d θ (RCLike.re (H^2).trace) := by
    refine ⟨rfl,by positivity,hd,hCl.trans_le hC,?_,?_,?_,?_,h₁,h₂,
      fun i => (hrow i).le,?_⟩
    · intro i j
      simp only [symEntries,hs i j,eq_comm]
    · rintro ⟨i,j⟩
      simp only [symEntries]
      split <;> linarith [(ha i j).1]
    · intro i j
      simp only [symEntries]
      split <;> linarith [(ha i j).2]
    · rw [Fintype.sum_prod_type]
      simp [hrow,sum_add_distrib,h₁,hθ]
    · simp only [hrow,add_mul,sum_add_distrib,← mul_sum,h₁,← sq,h₂,mul_zero,zero_add]
  rw [trace_spectral_power hH 3]
  exact S.uniform_skewness hrow hCl hC

end UniformMatrix

/-- Combining both spectral branches in Segment 5. The negative term uses
s₀ before the mean of J is added; the remainder keeps that same s₀. -/
theorem shifted_threshold_global {l w s b : ℝ}
    (hl : 1 < l) (hl' : l ≤ 2) (hs : 0 < s) (hw : 0 ≤ w)
    (hws : s < w → w < (1+l)*s) (hb : 0 ≤ b) :
    (1-G l b)^2 + shiftLeft l s w b ≤ -penalty l s w * U l b ^ 2 +
      (1+w)*l^2*max (1-b-(1-1/l+shiftHeight l w/l)) 0 ^ 2 + rem l s w b := by
  by_cases h : l*b ≤ 1
  · have hu : U l b = 1 := by
      simp [U,W,h,(show 0 < l by linarith).ne']
    have he := shifted_threshold (s:=s) hw h
    dsimp only at he
    rw [shifted_threshold_identity hl h] at he
    rw [hu]
    unfold shiftLeft penalty
    linarith only [he,rem_nonneg (l:=l) (g:=s) (w:=w) hb]
  · have hg : G l b = 1 := by
      have hb' : 0 < b := hb.lt_of_ne (by rintro rfl; simp at h)
      simp [G,W,h,hb'.ne']
    have he := noncommutative_spectral_shift hl hl' hs hw hws hb
    unfold shiftRight at he
    rw [hg] at he ⊢
    have hz : 0 ≤ (1+w)*l^2*max (1-b-(1-1/l+shiftHeight l w/l)) 0 ^ 2 := by positivity
    linarith only [hz,he]

end PermR107Core.Shift

