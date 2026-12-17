module
public import PermPaper4Barriers.GradQuadratic
public import PermPaper4Barriers.BandGlynn

open MvPolynomial Finset
noncomputable section
namespace PermPaper4Barriers.Grad
@[expose] public section

/-- A finite coordinate chart always exists. Results below permit any chart. -/
def chart (I K : Type) [Fintype I] [Field K] (n : ℕ) :
    LinearMap.range (gradient I K n) ≃ₗ[K]
      (Fin (Module.finrank K (LinearMap.range (gradient I K n))) → K) := by
  letI := forms_finite I K n
  letI := (gradient I K n).finiteDimensional_range
  exact (Module.finBasis K _).equivFun

variable {K σ I ι : Type} [Field K] [CharZero K] [Fintype ι] {n : ℕ}

/-- Opens on K-points are complements of common zero sets. -/
def ZariskiOpen (U : Set (I → K)) : Prop :=
  ∃ S : Set (MvPolynomial I K), ∀ x, x ∈ U ↔ ∃ g ∈ S, eval x g ≠ 0

omit [CharZero K] in
theorem principal_inside {U : Set (I → K)} (hU : ZariskiOpen U) (hn : U.Nonempty) :
    ∃ g : MvPolynomial I K, g ≠ 0 ∧ ∀ u, eval u g ≠ 0 → u ∈ U := by
  obtain ⟨S,hS⟩ := hU
  obtain ⟨u,hu⟩ := hn
  obtain ⟨g,hg,he⟩ := (hS u).mp hu
  exact ⟨g,fun h => he (by rw [h,map_zero]),fun x hx => (hS x).mpr ⟨g,hg,hx⟩⟩

theorem scaling_iff (f : MvPolynomial (ι × σ) K) (a : ι →₀ ℕ) :
    (∀ x, ∃ c, expand x f = monomial a c) ↔
    ∀ (x : ι → σ → K) (z : ι → K),
      eval (fun ij => x ij.1 ij.2 * z ij.1) f =
      eval (fun ij => x ij.1 ij.2) f * ∏ i, z i ^ a i := by
  constructor
  · intro h x z
    obtain ⟨c,hc⟩ := h x
    have he := expand_eval x (fun _ => 1) f
    simp [hc,eval_monomial] at he
    rw [← expand_eval,hc,eval_monomial,Finsupp.prod_fintype _ _ (by simp),← he]
  intro h x
  refine ⟨eval (fun ij => x ij.1 ij.2) f,MvPolynomial.funext (fun z => ?_)⟩
  rw [expand_eval,h,eval_monomial,Finsupp.prod_fintype _ _ (by simp)]

variable [Fintype I] [Fintype σ]
  (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

/-- One full gradient for each parent, directly from the linear-factor parameters. -/
def parents (u : ι × Fin n × I → K) (ij : ι × σ) := node e (fun t => u (ij.1,t)) ij.2

omit [Fintype ι] [Fintype σ] in
theorem parents_eval (u : ι × Fin n × I → K) (ij : ι × σ) :
    eval u (allSlots e ij) = parents e u ij := by
  rw [allSlots,eval_rename,slot_eval]
  rfl

omit [Fintype ι] [Fintype σ] in
theorem open_parent_identity {U : Set (ι × Fin n × I → K)}
    (hu : ZariskiOpen U) (hne : U.Nonempty)
    (f : MvPolynomial (ι × σ) K)
    (hf : ∀ u ∈ U, eval (parents e u) f = 1) : IdentityOn (Set.range (node e)) f := by
  obtain ⟨g,hg,hU⟩ := principal_inside hu hne
  apply extend_from_slots (allSlots e) g hg _ (slot_surjection e)
  intro u h
  simpa only [parents_eval] using hf u (hU u h)

/-- The unconditional cutoff for each input degree. -/
def bound (n : ℕ) := if n = 2 then 2 else 3

theorem alln_faithful (hn : 2 ≤ n) :
    Faithful (bound n) (Set.range (node e)) := by
  by_cases h : n = 2
  · subst n
    exact quadratic_faithful e
  rw [bound,ite_eq_right h]
  exact Cubic.cubic_faithful e (by omega)

theorem alln_secant (m : ℕ) (hn : 2 ≤ n) :
    Faithful (bound n * m) (secantCone (Fin m) (Set.range (node e))) :=
  gradient_secant e m hn (alln_faithful e hn)

theorem alln_pure_residual (hn : 2 ≤ n) {U : Set (ι × Fin n × I → K)}
    (hu : ZariskiOpen U) (hne : U.Nonempty) (P : Forms I K n)
    (f : MvPolynomial σ K) (h0 : constantCoeff f = 0)
    (hd : f.totalDegree ≤ bound n * Fintype.card ι) :
    ¬ ∀ u ∈ U, eval (parents e u) (aeval (residual ι (coords e P)) f) = 1 := by
  intro h
  exact pure_residual (alln_faithful e hn) (cone e (by omega)) _ f h0 hd
    (open_parent_identity e hu hne _ h)

variable [DecidableEq ι]

theorem alln_nonlinear {τ : Type} [Fintype τ] (hn : 2 ≤ n)
    {U : Set (ι × Fin n × I → K)} (hu : ZariskiOpen U) (hne : U.Nonempty)
    (P : Forms I K n) (H : τ → MvPolynomial (ι × σ) K)
    (a : τ → ι →₀ ℕ) (d : τ → ℕ) (l : ∀ t, Fin (d t + 1) → σ → K)
    (hom : ∀ t (x : ι → σ → K) (z : ι → K),
      eval (fun ij => x ij.1 ij.2 * z ij.1) (H t) =
      eval (fun ij => x ij.1 ij.2) (H t) * ∏ i, z i ^ a t i)
    (hb : ∀ t, d t + 1 + ∑ i, min (a t i) (bound n) ≤ bound n * Fintype.card ι) :
    ¬ ∀ u ∈ U, eval (parents e u) (∑ t, H t * ∏ j, residualRead ι (coords e P) (l t j)) = 1 := by
  intro h
  exact nonlinear_exclusion (alln_faithful e hn) (cone e (by omega)) _ H a d l
    (fun t => (scaling_iff _ _).mpr (hom t)) hb (open_parent_identity e hu hne _ h)

theorem gradient_on_open {b : ℕ} (hn : 2 ≤ n) (hc : Faithful b (Set.range (node e)))
    {U : Set (ι × Fin n × I → K)} (hu : ZariskiOpen U) (hne : U.Nonempty) (P : Forms I K n)
    (Q : σ → MvPolynomial (ι × σ) K)
    (he : ∀ u ∈ U, ∑ j, eval (parents e u) (Q j) *
      ((∑ i, parents e u (i,j)) - coords e P j) = 1) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ b) →
      (∑ j, eval (fun ij : ι × σ => coords e P ij.2) (block (Q j) a) * coords e P j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex b (fun _ => ⟨b, Nat.lt_succ_self _⟩) ∈ supportSet Q ∧
    (b + 1) ^ Fintype.card ι ≤ (supportSet Q).card ∧
    b * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  apply actual_blocks hc (cone e (by omega)) _ Q
  apply open_parent_identity e hu hne
  intro u h
  simpa only [residual,map_sum,map_sub,map_mul,eval_X,eval_C] using he u h

def target (K : Type) [Field K] (n : ℕ) : Forms (Fin n × Fin n) K n :=
  ⟨Band.permanent K n, by
    rw [mem_homogeneousSubmodule,Band.permanent]
    apply IsHomogeneous.sum
    intro p _
    simpa using IsHomogeneous.prod univ (fun i => (X (p i,i) : MvPolynomial (Fin n × Fin n) K))
      (fun _ => 1) (fun i _ => isHomogeneous_X K (p i,i))⟩

/-- All orders of the actual permanent. No assumption on the equations of the split cone. -/
theorem permanent_gradient (m : ℕ) (hn : 2 ≤ n)
    (E : LinearMap.range (gradient (Fin n × Fin n) K n) ≃ₗ[K] (σ → K))
    {U : Set (Fin m × Fin n × Fin n × Fin n → K)} (hu : ZariskiOpen U) (hne : U.Nonempty)
    (Q : σ → MvPolynomial (Fin m × σ) K)
    (he : ∀ u ∈ U, ∑ j, eval (parents E u) (Q j) *
      ((∑ i, parents E u (i,j)) - coords E (target K n) j) = 1) :
    let p := coords E (target K n)
    (∀ a : Fin m →₀ ℕ, (∀ i, a i ≤ bound n) →
      (∑ j, eval (fun ij : Fin m × σ => p ij.2) (block (Q j) a) * p j) =
        -(((∑ i, a i).factorial : K) / ∏ i, ((a i).factorial : K)) ∧
      ∃ j, block (Q j) a ≠ 0) ∧
    boxIndex (bound n) (fun _ => ⟨bound n, Nat.lt_succ_self _⟩) ∈ supportSet Q ∧
    (bound n + 1) ^ m ≤ (supportSet Q).card ∧
    bound n * m ≤ univ.sup (fun j => (Q j).totalDegree) := by
  simpa only [Fintype.card_fin] using gradient_on_open E hn (alln_faithful E hn)
    hu hne (target K n) Q he

end
end PermPaper4Barriers.Grad
