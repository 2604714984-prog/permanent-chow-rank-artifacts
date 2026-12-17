module
public import PermPaper4Barriers.GradPhysical
public import PermPaper4Barriers.GradHessian

open Matrix MvPolynomial Finset
noncomputable section
namespace PermPaper4Barriers.Grad.Sharp
@[expose] public section

variable {K σ : Type} [Field K]

theorem read_degree (u : K) (F : Ternary K → MvPolynomial σ K)
    {d : ℕ} (h : ∀ x, (F x).IsHomogeneous d) (i : Fin 3) :
    (read (C u) F i).IsHomogeneous d :=
  ((((h _).sub (h _)).sub (h _)).sub (h _)).C_mul _

theorem hdet_degree (F : Ternary K → MvPolynomial σ K)
    (h : ∀ x, (F x).IsHomogeneous 1) (x : Ternary K) :
    (hdet F x).IsHomogeneous 3 := by
  have he (i j : Fin 3) : (hessian F x i j).IsHomogeneous 1 :=
    ((((((h _).sub (h _)).sub (h _)).sub (h _)).add (h _)).add (h _)).add (h _)
  have t (i j k l m n : Fin 3) :
      ((hessian F x i j) * (hessian F x k l) * (hessian F x m n)).IsHomogeneous 3 :=
    ((he i j).mul (he k l)).mul (he m n)
  rw [hdet,det_fin_three]
  exact (((((t ..).sub (t ..)).sub (t ..)).add (t ..)).add (t ..)).sub (t ..)

theorem minor_degree (u : K) (F : Ternary K → MvPolynomial σ K)
    (h : ∀ x, (F x).IsHomogeneous 1) :
    (minor (C u) F).IsHomogeneous 4 :=
  ((read_degree u F h 1).mul (read_degree u _ (hdet_degree F h) 2)).sub
    ((read_degree u F h 2).mul (read_degree u _ (hdet_degree F h) 1))

theorem minor_eval (u : K) (F : Ternary K → MvPolynomial σ K) (g : Ternary K → K)
    (p : σ → K) (h : ∀ x, eval p (F x) = g x) :
    eval p (minor (C u) F) = minor u g := by
  have hd (x : Ternary K) : eval p (hdet F x) = hdet g x := by
    rw [hdet,RingHom.map_det,hdet]
    congr 1
    ext i j
    simp [hessian,polar,h]
  simp only [minor,read,map_sub,map_mul,eval_C,h,hd]

variable [CharZero K] [Fintype σ]
  (e : LinearMap.range (gradient Cell K 3) ≃ₗ[K] (σ → K))

def coordinateEquiv : Forms Cell K 3 ≃ₗ[K] (σ → K) :=
  (LinearEquiv.ofInjective (gradient Cell K 3) (faithful (by decide))).trans e

def sliceRead (x : Ternary K) : (σ → K) →ₗ[K] K :=
  (point (n := 3) (slice x)).comp (coordinateEquiv e).symm.toLinearMap

def family (x : Ternary K) : MvPolynomial σ K := by
  classical
  exact ∑ j, C (sliceRead e x (Pi.single j 1)) * X j

theorem family_degree (x : Ternary K) : (family e x).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ (fun j _ => (isHomogeneous_X K j).C_mul _)

theorem family_eval (F : Forms Cell K 3) (x : Ternary K) :
    eval (coords e F) (family e x) = sliceEval F x := by
  classical
  let p := coordinateEquiv e F
  have ep : ∑ j, p j • (Pi.single j 1 : σ → K) = p := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  have he : eval p (family e x) = sliceRead e x p := by
    conv => rhs; rw [← ep]
    simp [family,mul_comm]
  change eval p (family e x) = _
  rw [he]
  change point (slice x) ((coordinateEquiv e).symm (coordinateEquiv e F)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- The quartic in full gradient coordinates from the two Hessian coefficients. -/
def obstruction : MvPolynomial σ K := minor (C (2⁻¹ : K)) (family e)

theorem quartic : (obstruction e).IsHomogeneous 4 :=
  minor_degree _ _ (family_degree e)

theorem obstruction_split (z : Fin 3 × Cell → K) :
    eval (node e z) (obstruction e) = 0 := by
  rw [obstruction, node, minor_eval _ _ _ _ (family_eval e _),split_slice,minor_product]

theorem obstruction_target :
    eval (coords e (permanent K)) (obstruction e) = -24 := by
  rw [obstruction,minor_eval _ _ _ _ (family_eval e _),permanent_slice,minor_specimen]

theorem obstruction_exact : (obstruction e).totalDegree = 4 := by
  apply (quartic e).totalDegree
  intro h
  have hz := obstruction_target e
  rw [h,map_zero] at hz
  norm_num at hz

omit [CharZero K] in
theorem target_eq_permanent : target K 3 = permanent K := by
  apply Subtype.ext
  change Band.permanent K 3 = ∑ p : Equiv.Perm (Fin 3), ∏ i, X (i,p i)
  unfold Band.permanent
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin 3))) _ _ ?_
  intro p
  refine Fintype.prod_equiv p _ _ ?_
  intro i
  simp

/-- Example 1 on the full physical split locus. The identity holds for every choice
of the three linear factors. The four pairings are exactly -1 at the permanent. -/
theorem sharpness :
    let p := coords e (target K 3)
    ∃ Q : σ → MvPolynomial (Unit × σ) K,
      IdentityOn (Set.range (node e)) (∑ j, Q j * residual Unit p j) ∧
      (∀ i : ℕ, i < 4 →
        (∑ j, eval (fun ij : Unit × σ => p ij.2)
          (block (Q j) (Finsupp.single () i)) * p j) = -1) ∧
      univ.sup (fun j => (Q j).totalDegree) = 3 := by
  rw [target_eq_permanent]
  let p := coords e (permanent K)
  have hp : eval p (obstruction e) ≠ 0 := by
    rw [show p = _ from rfl,obstruction_target]
    norm_num
  obtain ⟨Q,hQ,hb,hd⟩ := quartic_multiplier p (quartic e) hp
  refine ⟨Q,?_,?_,hd⟩
  · intro x hx
    obtain ⟨z,hz⟩ := hx ()
    have he : (fun ij : Unit × σ => x ij.1 ij.2) = fun ij => node e z ij.2 := by
      funext ij
      rw [hz]
    rw [he,hQ,obstruction_split,zero_sub,div_self (neg_ne_zero.mpr hp)]
  intro i hi
  rw [← hb i hi,paired_blocks]
  exact sum_congr rfl (fun j _ => congrArg (· * p j)
    (block_eval _ (fun _ => p) _))

end
end PermPaper4Barriers.Grad.Sharp
