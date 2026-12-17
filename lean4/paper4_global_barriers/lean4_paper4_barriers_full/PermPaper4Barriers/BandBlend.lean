module
public import PermPaper4Barriers.BandEndpoint
public import PermPaper4Barriers.BandRank
public import PermPaper4Barriers.BandGlynn

open MvPolynomial Finset Matrix
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {I K : Type} [Field K] {n m k l : ℕ}

def blend (w : Fin n × I → K) (t : Fin n → K) (i : I) := ∑ j, t j * w (j,i)

def restrictSymbol (w : Fin n × I → K) (H : MvPolynomial I K) : MvPolynomial (Fin n) K :=
  aeval (fun i => ∑ j : Fin n, X j * C (w (j,i))) H

def blendSymbol (t : Fin n → K) (H : MvPolynomial I K) : MvPolynomial (Fin n × I) K :=
  aeval (fun i => ∑ j : Fin n, C (t j) * X (j,i)) H

theorem restrict_eval (w : Fin n × I → K) (H : MvPolynomial I K) (t : Fin n → K) :
    eval t (restrictSymbol w H) = eval (blend w t) H := by
  rw [restrictSymbol,subst_eval]
  simp only [map_sum,map_mul,eval_X,eval_C]
  rfl

theorem blend_eval (w : Fin n × I → K) (H : MvPolynomial I K) (t : Fin n → K) :
    eval w (blendSymbol t H) = eval (blend w t) H := by
  rw [blendSymbol,subst_eval]
  simp only [map_sum,map_mul,eval_X,eval_C]
  rfl

theorem restrict_hom (w : Fin n × I → K) {H : MvPolynomial I K} (h : H.IsHomogeneous m) :
    (restrictSymbol w H).IsHomogeneous m := by
  unfold restrictSymbol
  simpa only [one_mul] using h.aeval (fun i => ∑ j : Fin n, X j * C (w (j,i)))
    (n := 1) (fun i => IsHomogeneous.sum _ _ _ fun j _ =>
      by rw [mul_comm]; exact (isHomogeneous_X K _).C_mul _)

theorem blend_hom (t : Fin n → K) {H : MvPolynomial I K} (h : H.IsHomogeneous m) :
    (blendSymbol t H).IsHomogeneous m := by
  unfold blendSymbol
  simpa only [one_mul] using h.aeval (fun i => ∑ j : Fin n, C (t j) * X (j,i))
    (n := 1) (fun i => IsHomogeneous.sum _ _ _ fun _ _ => (isHomogeneous_X K _).C_mul _)

variable [CharZero K]

theorem extract_parametric {H : MvPolynomial I K} (h : H.IsHomogeneous m)
    (d : Fin n →₀ ℕ) :
    ∃ p : MvPolynomial (Fin n × I) K, p.IsHomogeneous m ∧
      ∀ w, eval w p = (restrictSymbol w H).coeff d := by
  let F (w : Fin n × I → K) : Grad.Forms (Fin n) K m := ⟨_,restrict_hom w h⟩
  let L : Module.Dual K (Grad.Forms (Fin n) K m) :=
    (lcoeff K d).comp (homogeneousSubmodule _ _ _).subtype
  change ∃ p : MvPolynomial (Fin n × I) K, p.IsHomogeneous m ∧ ∀ w, eval w p = L (F w)
  clear_value L
  induction Grad.point_span L using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    refine ⟨blendSymbol t H,blend_hom t h,fun w => ?_⟩
    change _ = eval t (restrictSymbol w H)
    rw [blend_eval,restrict_eval]
  | zero => exact ⟨0,isHomogeneous_zero ..,by simp⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,hp,ep⟩ := hp
    obtain ⟨q,hq,eq⟩ := hq
    exact ⟨p+q,hp.add hq,by simp [ep,eq]⟩
  | smul a _ _ hp =>
    obtain ⟨p,hp,ep⟩ := hp
    exact ⟨C a*p,hp.C_mul _,by simp [ep]⟩

variable [Fintype I]

def powerForm (m : ℕ) (v : I → K) : Grad.Forms I K m :=
  ⟨(Grad.linear v)^m,by
    rw [mem_homogeneousSubmodule]
    simpa using (Grad.linear_degree v).pow m⟩

omit [CharZero K] in
theorem eval_blend (w : Fin n × I → K) (x : I → K) (t : Fin n → K) :
    eval x (Grad.linear (blend w t)) =
      ∑ j, t j * eval x (Grad.linear (fun i => w (j,i))) := by
  simp only [Grad.linear_eval,dotProduct,blend,mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

end
end PermPaper4Barriers.Band
