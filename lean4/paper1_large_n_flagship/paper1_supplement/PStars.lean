import PQuad
import PermExit1P1.EqualStars

/-! Lemmas 18 and 19. Transfer from the given field, the common
scaling, every star, the trace, and the rank over the original field. -/
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule Starting Filter
open scoped ComplexOrder MatrixOrder Topology
universe u
variable {K : Type u} [Field K] [CharZero K] {n d m j : ℕ} {γ : ℝ}

/-- The multiplier and input are transported and scaled together. -/
def Scalable (W : Space K m d) (γ : ℝ) : Prop :=
  ∀ {j : ℕ} (V : Space K m j),
    ∃ (Wc : Space ℂ m d) (Vc : Space ℂ m j) (s : Fin m → ℝ) (Q : P1.LayerOp m d),
      finrank ℂ Wc = finrank K W ∧ finrank ℂ Vc = finrank K V ∧
      Q.PosSemidef ∧ Q ≤ 1 ∧ Q.mulVecLin.range ≤ P1.scaledSpace s Wc ∧
      (∀ i, P1.stars Q i = ((γ*(m:ℝ)^(d-1):ℝ):ℂ)) ∧
      Q.trace = ((γ*(m:ℝ)^d/d:ℝ):ℂ) ∧
      (∀ i, Quad.tau (P1.scaledSpace s Vc) i = Quad.tau V i) ∧
      finrank ℂ (Transport.product (P1.scaledSpace s Wc) (P1.scaledSpace s Vc)) =
        finrank K (Transport.product W V)

theorem equal_stars (W : Space K m d) (h : balanced W γ) (hg : 0 < γ)
    (hd : 1 ≤ d ∧ d ≤ m) : Scalable W γ := by
  intro j V
  obtain ⟨Wc,Vc,hv,ht,hi,hz,hw⟩ := Transport.toComplex W V
  obtain ⟨s,_,Q,_,_,_,hp,hu,hs,hq,hr,_⟩ := P1.part1_1 hd
    (by simpa using hd.2 : 0+d ≤ m) γ hg (rows Wc) (basisInterior W Wc hi h) ⊥
  rw [rowSpace] at hr
  refine ⟨Wc,Vc,s,Q,hw,hv,hp,hu,hr,hs,hq,fun i => (DMix.scaled_tau Vc s i).trans (ht i),?_⟩
  rw [← hz,Transport.productP1,Transport.productP1,P1.sameProductRanks]

open Quad.VariableRate

/-- An explicit projection whose induced degree polytope has the
claimed interior, on the actual quadratic image of a parent. -/
def Result (e : Rate) (L : Parent K n) (R : Flags n) (hn : 2 ≤ n) :=
  ∃ H ⊆ Rᶜ, e.c₃*H.card ≤ 2*R.card ∧
    let U := Rᶜ \ H
    let W := Quad.retain (Quad.clean (PermExit1.J_i L hn) R) U
    n ≤ 2*U.card ∧ Quad.target W U e.γ ∧
    ∀ g : Labels Uᶜ U.card, Scalable (cut g W) e.γ

theorem quadratic_exception (e : Rate) (L : Parent K n) (R : Flags n)
    (hw : ∀ S, e.c*S.card ≤ dim (slotSpan L S)) (hn : 4 ≤ n)
    (ht : 2*(1+2/e.c₃)*R.card ≤ (n:ℝ)) (hm : 16 ≤ e.c^2*n)
    (hi : 8*(1+(R.card:ℝ))*(32*e.cut)^2 ≤ e.c^2*n) :
    Result e L R (by omega) := by
  obtain ⟨H,sub,bound,size,ranks⟩ := retainedRanks e (Ground.nested L (by omega)) hw R
    (by omega) ht hm hi
  let U := Rᶜ \ H
  have two : 2 ≤ U.card := by unfold U; omega
  have pos : 0 < (U.card:ℝ) := by exact_mod_cast (show 0 < U.card by omega)
  have it := interiorOfRanks ranks pos
  refine ⟨H,sub,bound,size,it,?_⟩
  intro g
  refine equal_stars _ ?_ e.interior.2.2.1 ⟨by decide,two⟩
  apply reindex
  rw [compl_compl]
  exact Ending.asTall it

/-- The constants depend only on the positive real rate. The input
can vary with n. The quantified bound permits any deletion of size o(n). -/
theorem quadratic_sublinear (c : ℝ) (hc : 0 < c)
    (t : ℕ → ℕ) (small : Tendsto (fun n => (t n:ℝ)/n) atTop (𝓝 0)) :
    let e := chooseRate c hc
    0 < e.γ ∧ e.c₃ = c^2/16 ∧
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n)
      (R : Flags n), R.card ≤ t n → (∀ S, c*S.card ≤ dim (slotSpan L S)) →
      ∃ hn : 2 ≤ n, Result e L R hn := by
  intro e
  have ce : e.c = c := rfl
  have he := e.pos
  have dp := cThreePos e
  have ep := cutPositive e
  have h : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  have hg : Tendsto (fun n : ℕ => 2*(1+2/e.c₃)*((t n:ℝ)/n)) atTop (𝓝 0) := by
    simpa using small.const_mul (2*(1+2/e.c₃))
  have hm : Tendsto (fun n : ℕ => 16*(n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using h.const_mul 16
  have hi : Tendsto (fun n : ℕ => 8*((n:ℝ)⁻¹+(t n:ℝ)/n)*(32*e.cut)^2) atTop (𝓝 0) := by
    simpa using (((h.add small).const_mul 8).mul_const ((32*e.cut)^2))
  refine ⟨e.interior.2.2.1,e.interior.1,?_⟩
  filter_upwards [eventually_ge_atTop 4,hg.eventually (ge_mem_nhds zero_lt_one),
    hm.eventually (ge_mem_nhds (sq_pos_of_pos he)),hi.eventually (ge_mem_nhds (sq_pos_of_pos he))]
    with n hn a b k K _ _ L R hr hw
  have pn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have r : (R.card:ℝ) ≤ t n := by exact_mod_cast hr
  refine ⟨by omega,quadratic_exception e L R hw hn ?_ ?_ ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ pn,one_mul] at a
    exact (mul_le_mul_of_nonneg_left r (by positivity)).trans a
  · rw [← div_eq_mul_inv,div_le_iff₀ pn] at b
    exact b
  · rw [← one_div,← add_div,← mul_div_assoc, div_mul_eq_mul_div,div_le_iff₀ pn] at k
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl r) (by positivity)) (sq_nonneg _)).trans k

end Perm86.P2.Physical
