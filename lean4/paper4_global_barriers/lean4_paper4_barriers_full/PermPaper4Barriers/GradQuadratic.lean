module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PermPaper4Barriers.CubicFaithfulness

noncomputable section
open MvPolynomial Finset
namespace PermPaper4Barriers.Grad
open Cubic
@[expose] public section

variable {I σ K R : Type} [Field K] [CommRing R] [Algebra K R] [Fintype σ]

/-- Polarization in coefficient degree two. -/
def BilinearRep (E : R →ₗ[K] (σ → K)) (p : MvPolynomial σ K) : Prop :=
  ∃ B : R → R → K, (∀ x y, B x y = B y x) ∧
    (∀ x y z, B (x+y) z = B x z + B y z) ∧
    ∀ x, B x x = 2 * eval (E x) p

theorem quadratic_rep (E : R →ₗ[K] (σ → K)) (p : MvPolynomial σ K) (hp : p.IsHomogeneous 2) :
    BilinearRep E p := by
  change p ∈ homogeneousSubmodule σ K 2 at hp
  rw [← homogeneousSubmodule_one_pow,pow_two] at hp
  refine Submodule.mul_induction_on (C := BilinearRep E) hp ?_ ?_
  · intro a ha b hb
    obtain ⟨u,hu⟩ := as_linear E _ ha
    obtain ⟨v,hv⟩ := as_linear E _ hb
    exact ⟨fun x y => u x * v y + u y * v x, by intros; ring,
      by intros; simp only [map_add]; ring, by intros; simp only [map_mul,hu,hv]; ring⟩
  intro a b ha hb
  obtain ⟨U,hs,hu,he⟩ := ha
  obtain ⟨V,ht,hv,hf⟩ := hb
  exact ⟨fun x y => U x y + V x y,
    by intro x y; simp only [hs x y,ht x y], by intros; simp only [hu,hv]; ring,
    by intro x; simp only [he,hf,map_add,mul_add]⟩

variable [CharZero K]

/-- Double polarization exchanges one factor between products with a minus sign.
Three exchanges around a triangle force all pairings to be zero. -/
theorem quadratic_span (V : Submodule K R) (B : R → R → K)
    (hs : ∀ x y, B x y = B y x)
    (ha : ∀ x y z, B (x+y) z = B x z + B y z)
    (hz : ∀ x ∈ V, ∀ y ∈ V, B (x*y) (x*y) = 0) :
    ∀ f ∈ V ^ 2, ∀ g ∈ V ^ 2, B f g = 0 := by
  have hb (x y z : R) : B x (y+z) = B x y + B x z := by
    rw [hs,ha,hs y,hs z]
  have share (x y z : R) (hx : x ∈ V) (hy : y ∈ V) (hz' : z ∈ V) :
      B (x*y) (x*z) = 0 := by
    have h := hz x hx _ (V.add_mem hy hz')
    rw [mul_add,ha,hb,hb,hz x hx y hy,hz x hx z hz',hs (x*z) (x*y)] at h
    suffices he : (2 : K) * B (x*y) (x*z) = 0 from
      (mul_eq_zero.mp he).resolve_left (by norm_num)
    linear_combination h
  have swap (x w y z : R) (hx : x ∈ V) (hw : w ∈ V) (hy : y ∈ V) (hz' : z ∈ V) :
      B (x*y) (w*z) + B (w*y) (x*z) = 0 := by
    have h := share _ y z (V.add_mem hx hw) hy hz'
    rw [add_mul,add_mul,ha,hb,hb,share _ _ _ hx hy hz',share _ _ _ hw hy hz'] at h
    simpa using h
  rw [pow_two]
  intro f hf g hg
  refine Submodule.mul_induction_on (C := fun p => B p g = 0) hf ?_ ?_
  case refine_2 => intro a b h1 h2; rw [ha,h1,h2,zero_add]
  intro x hx y hy
  refine Submodule.mul_induction_on (C := fun p => B (x*y) p = 0) hg ?_ ?_
  case refine_2 => intro a b h1 h2; rw [hb,h1,h2,zero_add]
  intro w hw z hz'
  have h1 := swap x w y z hx hw hy hz'
  have h2 := swap y w x z hy hw hx hz'
  have h3 := swap y x w z hy hx hw hz'
  rw [mul_comm y x,mul_comm w x] at h2
  rw [mul_comm y w] at h3
  suffices he : (2 : K) * B (x*y) (w*z) = 0 from
    (mul_eq_zero.mp he).resolve_left (by norm_num)
  linear_combination h1 + h2 - h3

variable [Fintype I]

theorem split_quadratic (e : Forms I K 2 →ₗ[K] (σ → K))
    (he : Function.Surjective e) (f : MvPolynomial σ K) (hf : f.IsHomogeneous 2)
    (hz : ∀ z, eval (e (splitForm z)) f = 0) : f = 0 := by
  obtain ⟨B,hs,ha,hd⟩ := quadratic_rep (e.comp (project 2)) _ hf
  have h (x : MvPolynomial I K) (hx : x ∈ homogeneousSubmodule I K 1)
      (y : MvPolynomial I K) (hy : y ∈ homogeneousSubmodule I K 1) : B (x*y) (x*y) = 0 := by
    obtain ⟨u,rfl⟩ := linear_repr _ hx
    obtain ⟨v,rfl⟩ := linear_repr _ hy
    let z : Fin 2 × I → K := fun ji => ![u,v] ji.1 ji.2
    have heq : linear u * linear v = (splitForm z).val := by
      change _ = ∏ j : Fin 2, linear (fun i => z (j,i))
      rw [Fin.prod_univ_two]
      rfl
    rw [heq,hd,LinearMap.comp_apply,project_val,hz,mul_zero]
  have hall := quadratic_span _ B hs ha h
  rw [homogeneousSubmodule_one_pow] at hall
  apply MvPolynomial.funext
  intro y
  obtain ⟨x,rfl⟩ := he y
  have hv := hall _ x.property _ x.property
  rw [hd,LinearMap.comp_apply,project_val] at hv
  rw [map_zero]
  exact (mul_eq_zero.mp hv).resolve_left (by norm_num)

theorem quadratic_faithful (e : LinearMap.range (gradient I K 2) ≃ₗ[K] (σ → K)) :
    Faithful 2 (Set.range (node e)) := by
  intro f d hd hf hz
  cases isEmpty_or_nonempty σ with
  | inl h =>
    have h0 := hz _ (Set.mem_range_self (0 : Fin 2 × I → K))
    rw [eq_C_of_isEmpty f,eval_C] at h0
    rw [eq_C_of_isEmpty f,h0,map_zero]
  | inr h =>
    obtain ⟨i⟩ := h
    have hp := hf.mul (isHomogeneous_X_pow (R := K) i (2-d))
    rw [Nat.add_sub_of_le hd] at hp
    have eq := split_quadratic (coords e)
      (e.surjective.comp (LinearMap.surjective_rangeRestrict _)) _ hp (by
        intro z
        rw [map_mul]
        exact mul_eq_zero_of_left (hz _ (Set.mem_range_self z)) _)
    exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (X_ne_zero i))

theorem quadratic_secant (e : LinearMap.range (gradient I K 2) ≃ₗ[K] (σ → K)) (m : ℕ) :
    Faithful (2*m) (secantCone (Fin m) (Set.range (node e))) :=
  gradient_secant e m le_rfl (quadratic_faithful e)

variable (e : LinearMap.range (gradient I K 2) ≃ₗ[K] (σ → K))
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem quadratic_gradient
    (P : Forms I K 2) (Q : σ → MvPolynomial (ι × σ) K)
    (g : MvPolynomial (ι × Fin 2 × I) K) (hg : g ≠ 0)
    (he : ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ j, Q j * residual ι (coords e P) j) = 1) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ 2) →
      (∑ j, eval (fun ij : ι × σ => coords e P ij.2) (block (Q j) a) * coords e P j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex 2 (fun _ => ⟨2, Nat.lt_succ_self 2⟩) ∈ supportSet Q ∧ 3 ^ Fintype.card ι ≤ (supportSet Q).card ∧
    2 * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  exact open_actual_blocks e le_rfl (quadratic_faithful e) P Q g hg he

theorem quadratic_nonlinear {τ : Type} [Fintype τ]
     (P : Forms I K 2)
    (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ)
    (l : ∀ t, Fin (d t + 1) → σ → K)
    (hom : ∀ t x, ∃ c, expand x (H t) = monomial (a t) c)
    (hb : ∀ t, d t + 1 + ∑ i, min (a t i) 2 ≤ 2 * Fintype.card ι)
    (g : MvPolynomial (ι × Fin 2 × I) K) (hg : g ≠ 0) :
    ¬ ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ t, H t * ∏ j, residualRead ι (coords e P) (l t j)) = 1 := by
  exact open_nonlinear e le_rfl (quadratic_faithful e) P H a d l hom hb g hg

namespace Quad

abbrev Cell := Fin 2 × Fin 2

/-- Three distinct coordinate directions in the physical four-dimensional input. -/
def pick : Fin 3 → Cell := ![(0,0), (0,1), (1,0)]

def basis (i : Fin 3) : Cell → K := Pi.single (pick i) 1

def squareSum (K : Type) [Field K] : Forms Cell K 2 :=
  ⟨∑ i, X (pick i) ^ 2,
    IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow (pick i) 2)⟩

def hessian (f : Forms Cell K 2) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => eval (basis i + basis j) f.val -
    eval (basis i) f.val - eval (basis j) f.val

omit [CharZero K] in
theorem determinant_split (z : Fin 2 × Cell → K) :
    (hessian (splitForm z)).det = 0 := by
  let u := fun i => eval (basis i) (linear (fun a => z (0,a)))
  let v := fun i => eval (basis i) (linear (fun a => z (1,a)))
  have ha (i j : Fin 3) (y : Cell → K) :
      eval (basis i + basis j) (linear y) =
        eval (basis i) (linear y) + eval (basis j) (linear y) := by
    simp [linear,mul_add,sum_add_distrib]
  have hh (i j : Fin 3) : hessian (splitForm z) i j = u i * v j + u j * v i := by
    unfold u v
    simp only [hessian,Matrix.of_apply,splitForm,Fin.prod_univ_two,map_mul,ha]
    ring
  rw [Matrix.det_fin_three]
  simp only [hh]
  ring

omit [CharZero K] in
theorem determinant_squareSum : (hessian (squareSum K)).det = 8 := by
  rw [Matrix.det_fin_three]
  norm_num [hessian,squareSum,basis,pick,Fin.sum_univ_three,Pi.single_apply]

variable (u : LinearMap.range (gradient Cell K 2) ≃ₗ[K] (σ → K))

def hessRead (i j : Fin 3) : (σ → K) →ₗ[K] K :=
  let E := (LinearEquiv.ofInjective (gradient Cell K 2) (faithful (by decide))).trans u
  ((point (basis i + basis j) - point (basis i) - point (basis j))
    : Module.Dual K (Forms Cell K 2)).comp E.symm.toLinearMap

def poly : Matrix (Fin 3) (Fin 3) (MvPolynomial σ K) := by
  classical
  exact Matrix.of fun i j => ∑ t, C (hessRead u i j (Pi.single t 1)) * X t

theorem poly_eval (f : Forms Cell K 2) :
    eval (coords u f) (poly u).det = (hessian f).det := by
  classical
  let E := (LinearEquiv.ofInjective (gradient Cell K 2) (faithful (by decide))).trans u
  let p := E f
  have ep : ∑ j, p j • (Pi.single j 1 : σ → K) = p := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [RingHom.map_det]
  congr 1
  ext i j
  have he : eval p (poly u i j) = hessRead u i j p := by
    conv => rhs; rw [← ep]
    simp [poly,mul_comm]
  change eval p (poly u i j) = _
  rw [he]
  change (point (basis i + basis j) - point (basis i) - point (basis j) :
      Module.Dual K (Forms Cell K 2)) (E.symm (E f)) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem poly_cubic : (poly u).det.IsHomogeneous 3 := by
  have he (i j : Fin 3) : (poly u i j).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ (fun t _ => (isHomogeneous_X K t).C_mul _)
  have t (i j k l m n : Fin 3) :
      ((poly u i j) * (poly u k l) * (poly u m n)).IsHomogeneous 3 :=
    ((he i j).mul (he k l)).mul (he m n)
  rw [Matrix.det_fin_three]
  exact (((((t ..).sub (t ..)).sub (t ..)).add (t ..)).add (t ..)).sub (t ..)

theorem cubic_failure : ¬ Faithful 3 (Set.range (node u)) := by
  intro hc
  have hz := hc _ _ le_rfl (poly_cubic u) (by
    rintro _ ⟨z,rfl⟩
    rw [node,poly_eval,determinant_split])
  have hv := poly_eval u (squareSum K)
  rw [hz,map_zero,determinant_squareSum] at hv
  norm_num at hv

end Quad

end
end PermPaper4Barriers.Grad
