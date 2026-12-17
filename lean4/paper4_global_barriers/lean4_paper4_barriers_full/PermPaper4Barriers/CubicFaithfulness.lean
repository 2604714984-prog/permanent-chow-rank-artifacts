module
public import PermPaper4Barriers.CubicInduction
public import PermPaper4Barriers.GradSecant
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

noncomputable section
open Finset MvPolynomial
namespace PermPaper4Barriers.Cubic
open Grad
@[expose] public section
variable {I σ K R : Type} [Field K] [CommRing R] [Algebra K R]

theorem linear_repr [Fintype I] (p : MvPolynomial I K) (hp : p ∈ homogeneousSubmodule I K 1) :
    ∃ v : I → K, linear v = p := by
  classical
  rw [homogeneousSubmodule_one_eq_span_X] at hp
  induction hp using Submodule.span_induction with
  | mem q h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨Pi.single i 1, by simp [linear,Pi.single_apply,ite_mul]⟩
  | zero => exact ⟨0,by simp [linear]⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨v,rfl⟩ := ih
    obtain ⟨w,rfl⟩ := jh
    exact ⟨v+w,by simp [linear,add_mul,sum_add_distrib]⟩
  | smul t _ _ ih =>
    obtain ⟨v,rfl⟩ := ih
    exact ⟨t • v,by simp [linear,smul_eq_C_mul,mul_sum,mul_assoc]⟩

def symProd (u v w : R →ₗ[K] K) : Tri K R where
  f := sym (fun a b c => u a * v b * w c)
  left := by intros; unfold sym; ring
  right := by intros; unfold sym; ring
  add := by intros; simp only [sym,map_add]; ring
  smul := by intros; simp only [sym,map_smul,smul_eq_mul]; ring

def Tri.plus (T U : Tri K R) : Tri K R where
  f a b c := T.f a b c + U.f a b c
  left := by intros; rw [T.left,U.left]
  right := by intros; rw [T.right,U.right]
  add := by intros; rw [T.add,U.add]; ring
  smul := by intros; rw [T.smul,U.smul,mul_add]

variable [Fintype σ] (L : R →ₗ[K] (σ → K))

theorem as_linear (p : MvPolynomial σ K) (hp : p ∈ homogeneousSubmodule σ K 1) :
    ∃ u : R →ₗ[K] K, ∀ x, eval (L x) p = u x := by
  obtain ⟨v,rfl⟩ := linear_repr p hp
  refine ⟨{ toFun := fun x => eval (L x) (linear v)
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intros; simp [linear,mul_add,sum_add_distrib]
  · intros; simp [linear,mul_sum,mul_left_comm]

def represented (p : MvPolynomial σ K) := ∃ T : Tri K R, ∀ x, T.f x x x = 6 * eval (L x) p

omit [Fintype σ] in
theorem rep_add {p q : MvPolynomial σ K} (hp : represented L p) (hq : represented L q) :
    represented L (p+q) := by
  obtain ⟨T,ht⟩ := hp
  obtain ⟨U,hu⟩ := hq
  exact ⟨T.plus U,by intro x; simp only [Tri.plus,ht,hu,map_add,mul_add]⟩

theorem represent (p : MvPolynomial σ K) (hp : p.IsHomogeneous 3) : represented L p := by
  change p ∈ homogeneousSubmodule σ K 3 at hp
  rw [← homogeneousSubmodule_one_pow,pow_succ,pow_two] at hp
  refine Submodule.mul_induction_on (C := represented L) hp ?_ (fun _ _ => rep_add L)
  intro r hr c hc
  refine Submodule.mul_induction_on (C := fun q => represented L (q*c)) hr ?_
    (fun _ _ h1 h2 => by rw [add_mul]; exact rep_add L h1 h2)
  intro a ha b hb
  obtain ⟨u,hu⟩ := as_linear L _ ha
  obtain ⟨v,hv⟩ := as_linear L _ hb
  obtain ⟨w,hw⟩ := as_linear L _ hc
  exact ⟨symProd u v w,by intro x; simp only [symProd,sym,map_mul,hu,hv,hw]; ring⟩

variable [CharZero K] [Fintype I] {n : ℕ}

def project (n : ℕ) : MvPolynomial I K →ₗ[K] Forms I K n :=
  (homogeneousComponent n).codRestrict _ (homogeneousComponent_mem n)

omit [CharZero K] [Fintype I] in
theorem project_val (p : Forms I K n) : project n p.val = p :=
  Subtype.ext (homogeneousComponent_eq_self p.property)

theorem split_cubic (hn : 3 ≤ n) (e : Forms I K n →ₗ[K] (σ → K))
    (he : Function.Surjective e) (f : MvPolynomial σ K) (hf : f.IsHomogeneous 3)
    (hz : ∀ z, eval (e (splitForm z)) f = 0) : f = 0 := by
  obtain ⟨T,hT⟩ := represent (e.comp (project n)) f hf
  have h : ∀ w : Fin n → MvPolynomial I K, (∀ i, w i ∈ homogeneousSubmodule I K 1) →
      T.f (∏ i, w i) (∏ i, w i) (∏ i, w i) = 0 := by
    intro w hw
    choose v hv using fun i => linear_repr _ (hw i)
    let z : Fin n × I → K := fun ji => v ji.1 ji.2
    have hw' : (∏ i, w i) = (splitForm z).val := by
      change _ = ∏ i : Fin n, linear (v i)
      simp only [hv]
    rw [hw',hT,LinearMap.comp_apply,project_val,hz,mul_zero]
  have hall := all_products T _ hn h
  rw [homogeneousSubmodule_one_pow] at hall
  apply MvPolynomial.funext
  intro y
  obtain ⟨p,rfl⟩ := he y
  have hv := hall _ p.property _ p.property _ p.property
  rw [hT,LinearMap.comp_apply,project_val] at hv
  rw [map_zero]
  exact (mul_eq_zero.mp hv).resolve_left (by norm_num)

theorem split_faithful (hn : 3 ≤ n) (e : Forms I K n →ₗ[K] (σ → K))
    (he : Function.Surjective e) : Faithful 3 (Set.range (fun z => e (splitForm z))) := by
  intro f d hd hf hz
  cases isEmpty_or_nonempty σ with
  | inl h =>
    have e0 := hz _ (Set.mem_range_self (0 : Fin n × I → K))
    rw [eq_C_of_isEmpty f,eval_C] at e0
    rw [eq_C_of_isEmpty f,e0,map_zero]
  | inr h =>
    obtain ⟨i⟩ := h
    have hp := hf.mul (isHomogeneous_X_pow (R := K) i (3-d))
    rw [Nat.add_sub_of_le hd] at hp
    have eq := split_cubic hn e he _ hp (by
      intro z
      rw [map_mul,hz _ (Set.mem_range_self z),zero_mul])
    exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (X_ne_zero i))

variable (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

theorem cubic_faithful (hn : 3 ≤ n) : Faithful 3 (Set.range (node e)) := by
  apply split_faithful hn (coords e)
  exact e.surjective.comp (LinearMap.surjective_rangeRestrict _)

theorem cubic_secant (hn : 3 ≤ n) (m : ℕ) :
    Faithful (3*m) (secantCone (Fin m) (Set.range (node e))) :=
  gradient_secant e m (by omega) (cubic_faithful e hn)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cubic_gradient (hn : 3 ≤ n) 
    (P : Forms I K n) (Q : σ → MvPolynomial (ι × σ) K)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0)
    (he : ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ j, Q j * residual ι (coords e P) j) = 1) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ 3) →
      (∑ j, eval (fun ij : ι × σ => coords e P ij.2) (block (Q j) a) * coords e P j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex 3 (fun _ => ⟨3, Nat.lt_succ_self 3⟩) ∈ supportSet Q ∧ 4 ^ Fintype.card ι ≤ (supportSet Q).card ∧
    3 * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  exact open_actual_blocks e (by omega) (cubic_faithful e hn) P Q g hg he

theorem cubic_nonlinear {τ : Type} [Fintype τ] (hn : 3 ≤ n)
     (P : Forms I K n)
    (H : τ → MvPolynomial (ι × σ) K) (a : τ → ι →₀ ℕ) (d : τ → ℕ)
    (l : ∀ t, Fin (d t + 1) → σ → K)
    (hom : ∀ t x, ∃ c, expand x (H t) = monomial (a t) c)
    (hb : ∀ t, d t + 1 + ∑ i, min (a t i) 3 ≤ 3 * Fintype.card ι)
    (g : MvPolynomial (ι × Fin n × I) K) (hg : g ≠ 0) :
    ¬ ∀ u, eval u g ≠ 0 → eval (fun ij => eval u (allSlots e ij))
      (∑ t, H t * ∏ j, residualRead ι (coords e P) (l t j)) = 1 := by
  exact open_nonlinear e (by omega) (cubic_faithful e hn) P H a d l hom hb g hg

end
end PermPaper4Barriers.Cubic
