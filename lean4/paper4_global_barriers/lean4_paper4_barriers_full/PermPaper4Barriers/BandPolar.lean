module
public import PermPaper4Barriers.BandBlend
public import PermPaper4Barriers.BandCoeff

open MvPolynomial Finset Matrix
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section

abbrev Slice (n d : ℕ) := {s : Finset (Fin n) // s.card = d}

variable {K I : Type} [Field K] [CharZero K] [Fintype I] {n d k l : ℕ}

theorem read_power (w : Fin n × I → K) (L : Module.Dual K (Grad.Forms I K d)) :
    ∃ P : MvPolynomial (Fin n) K, P.IsHomogeneous d ∧
      (∀ t, eval t P = L (powerForm d (blend w t))) ∧
      ∀ s : Slice n d, P.coeff (sqIdx s.val) = (d.factorial : K) * L (faceProduct s w) := by
  induction Grad.point_span L using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x,rfl⟩ := hy
    let a := fun j : Fin n => eval x (Grad.linear (fun i => w (j,i)))
    refine ⟨(∑ j, a j • X j : MvPolynomial (Fin n) K)^d,?_,?_,?_⟩
    · have h : (∑ j, a j • X j : MvPolynomial (Fin n) K).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun j _ => by rw [smul_eq_C_mul]; exact (isHomogeneous_X K _).C_mul _
      simpa using h.pow d
    · intro t
      change _ = eval x ((Grad.linear (blend w t))^d)
      simp only [map_pow,eval_blend,map_sum,smul_eq_C_mul,map_mul,eval_C,eval_X,a,mul_comm]
    · intro s
      change _ = _ * eval x (∏ j ∈ s.val, Grad.linear (fun i => w (j,i)))
      rw [coeff_linearCombination_X_pow_of_fintype,sq_sum,sq_multinomial,sq_prod,s.property,
        ite_eq_left rfl,map_prod]
  | zero => exact ⟨0,isHomogeneous_zero ..,by simp,by simp⟩
  | add _ _ _ _ hp hq =>
    obtain ⟨p,hp,ep,cp⟩ := hp
    obtain ⟨q,hq,eq,cq⟩ := hq
    refine ⟨p+q,hp.add hq,by simp [ep,eq],fun s => ?_⟩
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cp s,cq s,LinearMap.add_apply,mul_add]
  | smul c _ _ hp =>
    obtain ⟨p,hp,ep,cp⟩ := hp
    refine ⟨C c*p,hp.C_mul _,by simp [ep],fun s => ?_⟩
    rw [coeff_C_mul,cp s,LinearMap.smul_apply,smul_eq_mul,mul_left_comm]

def coupling (H : MvPolynomial I K) (h : H.IsHomogeneous (n-k-l))
    (s : Slice n k) (t : Slice n l) : MvPolynomial (Fin n × I) K :=
  if Disjoint s.val t.val then
    C (((k.factorial:K)*l.factorial) / n.factorial) *
      (extract_parametric h (sqIdx (univ \ (s.val ∪ t.val)))).choose
  else 0

omit [Fintype I] in
theorem coupling_degree (H : MvPolynomial I K) (h : H.IsHomogeneous (n-k-l))
    (s : Slice n k) (t : Slice n l) : (coupling H h s t).totalDegree ≤ n-k-l := by
  unfold coupling
  split
  · exact ((extract_parametric h _).choose_spec.1.C_mul _).totalDegree_le
  · simp

omit [Fintype I] in
theorem coupling_zero (h : (0 : MvPolynomial I K).IsHomogeneous (n-k-l))
    (s : Slice n k) (t : Slice n l) : coupling 0 h s t = 0 := by
  apply MvPolynomial.funext
  intro w
  unfold coupling
  split
  · rw [map_mul,(extract_parametric h _).choose_spec.2]
    simp [restrictSymbol]
  · rfl

/-- Polarization from the pure-power specification, with all factorials.
The coefficient of H already contains the factorial for the remaining slots. -/
theorem polarize (N : Module.Dual K (Grad.Forms I K n))
    (L : Module.Dual K (Grad.Forms I K k)) (R : Module.Dual K (Grad.Forms I K l))
    (H : MvPolynomial I K) (h : H.IsHomogeneous (n-k-l))
    (hp : ∀ v, N (powerForm n v) = L (powerForm k v) * R (powerForm l v) * eval v H)
    (w : Fin n × I → K) :
    N (Grad.splitForm w) = ∑ s : Slice n k, ∑ t : Slice n l,
      L (faceProduct s w) * R (faceProduct t w) * eval w (coupling H h s t) := by
  obtain ⟨P,hP,eP,cP⟩ := read_power w L
  obtain ⟨Q,hQ,eQ,cQ⟩ := read_power w R
  obtain ⟨D,_,eD,cD⟩ := read_power w N
  have e : D = P * Q * restrictSymbol w H := by
    apply MvPolynomial.funext
    intro x
    rw [eD,hp,map_mul,map_mul,eP,eQ,restrict_eval]
  have ce := cD ⟨univ,by simp⟩
  change D.coeff (sqIdx univ) = (n.factorial:K) * N (Grad.splitForm w) at ce
  rw [e,sq_coeff_triple _ _ _ hP hQ] at ce
  have hn : (n.factorial:K) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  apply mul_left_cancel₀ hn
  rw [← ce,mul_sum]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro t _
  rw [cP s,cQ t,coupling]
  split
  · rw [map_mul,eval_C,(extract_parametric h _).choose_spec.2]
    field_simp
  · simp

end
end PermPaper4Barriers.Band
