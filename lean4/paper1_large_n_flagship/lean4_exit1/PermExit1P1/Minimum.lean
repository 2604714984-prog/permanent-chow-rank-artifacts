module

public import PermExit1P1.Gram

@[expose] public section

open Finset Matrix Module
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


open Metric
namespace RowBasis
variable {N D : ℕ} (E : RowBasis N D)

theorem continuousPotential (p : Fin N → ℝ) : Continuous (E.potential p) := by
  have hs : Continuous (E.scaled) := by
    apply Continuous.matrix_mul continuous_const
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    unfold weight
    fun_prop
  have hg : Continuous E.gram :=
    continuous_const.add (hs.matrix_mul hs.matrix_conjTranspose)
  unfold potential
  apply Continuous.mul (Complex.continuous_re.comp hg.matrix_det)
  unfold dot
  fun_prop

theorem minimum {p : Fin N → ℝ} (hp : p ∈ interior (convexHull ℝ (degreeSet E))) :
    ∃ s, ∀ y, E.potential p s ≤ E.potential p y := by
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun I => E.potential p 0 / (E.minor I).re)).bddAbove
  let δ := r/2
  have hd : 0 < δ := by unfold δ; positivity
  apply (E.continuousPotential p).exists_forall_le' 0
  refine Filter.mem_cocompact.mpr ⟨closedBall 0 (|K|/δ),isCompact_closedBall _ _,?_⟩
  intro s hs
  change E.potential p 0 ≤ E.potential p s
  by_contra! h
  have hl : IsLinearMap ℝ (fun a => dot a s) := by
    constructor
    · intro a b
      simp [dot,add_mul,sum_add_distrib]
    · intro t a
      simp [dot, mul_assoc,mul_sum]
  have hsub : convexHull ℝ (degreeSet E) ⊆ {a | dot a s ≤ |K| + dot p s} := by
    apply convexHull_min _ (convex_halfSpace_le hl _)
    rintro _ ⟨I,hI,rfl⟩
    have hpos := (Complex.pos_iff.mp (E.minorPos hI)).1
    have hle := (le_div_iff₀ hpos).mpr (show Real.exp (dot (degVec I) s - dot p s) *
      (E.minor I).re ≤ E.potential p 0 by
        rw [mul_comm]; exact (E.lower s p I).trans h.le)
    have hb : E.potential p 0 / (E.minor I).re ≤ K := hK (Set.mem_range_self I)
    change dot (degVec I) s ≤ _
    linarith [Real.add_one_le_exp (dot (degVec I) s - dot p s),le_abs_self K]
  apply hs
  rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have bound (x : ℝ) (hx : |x| = δ) : x*s i ≤ |K| := by
    have hm : p + Pi.single i x ∈ ball p r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left]
      have hb : ‖(Pi.single i x : Fin N → ℝ)‖ ≤ δ := by
        rw [pi_norm_le_iff_of_nonneg hd.le]
        intro j
        by_cases he : j = i
        · simp [he, hx]
        simp [he,hd.le]
      exact hb.trans_lt (by unfold δ; linarith)
    have e : dot (p + Pi.single i x) s ≤ |K| + dot p s := hsub (hr' hm)
    rw [show dot (p + Pi.single i x) s = dot p s + x*s i by
      simp [dot,Pi.single_apply,add_mul,sum_add_distrib]] at e
    linarith
  rw [Real.norm_eq_abs,le_div_iff₀ hd,mul_comm,← abs_of_pos hd,← abs_mul]
  exact abs_le.mpr ⟨by linarith [bound (-δ) (by simp [abs_of_pos hd])],
    bound δ (abs_of_pos hd)⟩

end RowBasis
end Perm86.P1
