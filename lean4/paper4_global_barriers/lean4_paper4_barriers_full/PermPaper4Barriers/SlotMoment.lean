module
public import PermPaper4Barriers.GradPhysical
public import PermPaper4Barriers.BandCoeff

noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace PermPaper4Barriers.Slot
open Grad Band
@[expose] public section

variable {K I σ : Type} [Field K] [Fintype I] {n : ℕ}
abbrev Input (n : ℕ) (I K : Type) := Fin n × I → K

def permute (p : Equiv.Perm (Fin n)) (z : Input n I K) : Input n I K :=
  fun u => z (p u.1, u.2)

def mark (r : Fin n → I) (i : I) : MvPolynomial (Fin n) K :=
  ∑ j, if r j = i then X j else 0

theorem mark_linear (r : Fin n → I) (v : I → K) :
    aeval (mark r) (linear v) = ∑ j, C (v (r j)) * X j := by
  simp only [linear, map_sum, map_mul, aeval_C, aeval_X, mark, mul_sum]
  rw [sum_comm]
  simp [mul_ite]

theorem word (t : Finset (Fin n)) (f : Fin n → Fin n) :
    (∏ i ∈ t, (X (f i) : MvPolynomial (Fin n) K)) =
    monomial (∑ i ∈ t, Finsupp.single (f i) 1) 1 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, ih, sum_insert hi, show (X (f i) : MvPolynomial (Fin n) K) =
       monomial (Finsupp.single (f i) 1) 1 from rfl,monomial_mul_monomial,one_mul]

theorem word_test (f : Fin n → Fin n) :
    (∑ i, Finsupp.single (f i) 1) = sqIdx univ ↔ Function.Bijective f := by
  constructor
  · intro he
    apply Function.Surjective.bijective_of_finite
    intro j
    by_contra h
    have hn : ∀ i, f i ≠ j := fun i hi => h ⟨i,hi⟩
    have ht := congrArg (fun a : Fin n →₀ ℕ => a j) he
    simp [Finsupp.finsetSum_apply,hn,sq_apply] at ht
  exact fun hf => Equiv.sum_comp (Equiv.ofBijective f hf) (fun i => Finsupp.single i 1)

def read (r : Fin n → I) : Dual K (Forms I K n) :=
  (lcoeff K (sqIdx univ)).comp ((aeval (mark r)).toLinearMap.comp (homogeneousSubmodule I K n).subtype)

theorem sum_slots (r : Fin n → I) (z : Input n I K) :
    (∑ p : Equiv.Perm (Fin n), ∏ k, permute p z (k,r k)) = read r (splitForm z) := by
  change _ = (aeval (mark r) (∏ k, linear (fun i => z (k,i))) : MvPolynomial (Fin n) K).coeff (sqIdx univ)
  rw [map_prod]
  simp only [mark_linear,Fintype.prod_sum,prod_mul_distrib]
  simp only [← map_prod,word,
    coeff_sum,coeff_C_mul,coeff_monomial,word_test,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun (p : Equiv.Perm (Fin n)) _ => (p.symm : Fin n → Fin n))
  · exact fun p _ => mem_filter.mpr ⟨mem_univ _,p.symm.bijective⟩
  · intro p _ q _ he
    simpa using congrArg Equiv.symm (show p.symm = q.symm from Equiv.ext (congrFun he))
  · intro f hf
    exact ⟨(Equiv.ofBijective f (mem_filter.mp hf).2).symm,mem_univ _,rfl⟩
  · intro p _
    simpa [permute] using (Equiv.prod_comp p (fun i => z (i,r (p.symm i))))

def simple (t : Finset (Fin n)) (r : Fin n → I) (z : Input n I K) := ∏ k ∈ t, z (k,r k)

def tests (t : Finset (Fin n)) : Submodule K (Input n I K → K) :=
  Submodule.span K (Set.range (simple t))

theorem symmetric [Fintype σ] [CharZero K] (hn : 2 ≤ n)
    (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K)) (t : Finset (Fin n))
    (ht : t = ∅ ∨ t = univ) (f : Input n I K → K) (hf : f ∈ tests t) :
    ∃ a : MvPolynomial σ K, a.totalDegree ≤ 1 ∧
      ∀ z, ∑ p : Equiv.Perm (Fin n), f (permute p z) = eval (node e z) a := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨r,rfl⟩ := hf
    rcases ht with rfl|rfl
    · exact ⟨C (Fintype.card (Equiv.Perm (Fin n)) : K),by rw [totalDegree_C]; decide,by simp [simple]⟩
    have hsur : Function.Injective (coords e) := fun _ _ h =>
      faithful (by omega : 0 < n) (congrArg Subtype.val (e.injective h))
    obtain ⟨g,hg⟩ := (coords e).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hsur)
    let L : Dual K (σ → K) := (read r).comp g
    refine ⟨∑ j, C (L (Pi.single j 1)) * X j, ?_, fun z => ?_⟩
    · apply totalDegree_finsetSum_le
      intro j _
      exact (totalDegree_mul ..).trans (by simp)
    change (∑ p : Equiv.Perm (Fin n), ∏ k, permute p z (k,r k)) = _
    rw [sum_slots]
    have he : L (node e z) = read r (splitForm z) := by
      change read r ((g.comp (coords e)) (splitForm z)) = _
      rw [hg]; rfl
    rw [← he]
    conv_lhs => rw [← univ_sum_single (node e z),map_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro j _
    rw [map_mul,eval_C,eval_X, mul_comm,← smul_eq_mul,← map_smul]
    congr 1
    funext k
    by_cases hk : k = j <;> simp [hk]
  | zero => exact ⟨0,by simp,by simp⟩
  | add f g _ _ h k =>
    obtain ⟨a,ha,ea⟩ := h
    obtain ⟨b,hb,eb⟩ := k
    exact ⟨a+b,(totalDegree_add ..).trans (max_le ha hb),by simp [sum_add_distrib,ea,eb]⟩
  | smul c f _ h =>
    obtain ⟨a,ha,ea⟩ := h
    exact ⟨C c*a,(totalDegree_mul ..).trans (by simpa using ha),by simp [← mul_sum,ea]⟩

variable [CharZero K] [Fintype σ]
    (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

def atQuad (x : σ → K) : Dual K (restrictTotalDegree σ K 2) :=
  (aeval x).toLinearMap.comp (restrictTotalDegree σ K 2).subtype

theorem quadrature (hn : 2 ≤ n) (P : σ → K) :
    ∃ w : Input n I K →₀ K, ∀ f : MvPolynomial σ K, f.totalDegree ≤ 2 →
      (∑ z ∈ w.support, w z * eval (node e z) f) = eval P f := by
  have hp : atQuad P ∈ Submodule.span K (Set.range (fun z => atQuad (node e z))) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro f hf
    have hz (z) : eval (node e z) f.val = 0 :=
      (iInf_le (fun z => LinearMap.ker (atQuad (node e z))) z) hf
    have hd := (mem_restrictTotalDegree σ 2 f.val).mp f.property
    have he : f.val = 0 := by
      apply secant_total Unit (alln_faithful e hn) (cone e (by omega)) _
      · simp only [Fintype.card_unit, mul_one]
        exact hd.trans (by unfold bound; split <;> omega)
      intro x hx
      obtain ⟨z,hz'⟩ := hx ()
      simpa [← hz'] using hz z
    exact show eval P f.val = 0 by rw [he,map_zero]
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  refine ⟨w,fun f hf => ?_⟩
  have he := LinearMap.congr_fun hw (⟨f,(mem_restrictTotalDegree σ 2 f).mpr hf⟩)
  simpa only [Finsupp.sum,LinearMap.sum_apply, LinearMap.smul_apply,smul_eq_mul] using! he

omit [CharZero K] [Fintype σ] in
theorem invariant (p : Equiv.Perm (Fin n)) (z : Input n I K) :
    node e (permute p z) = node e z := by
  apply congrArg (coords e)
  exact Subtype.ext (Equiv.prod_comp p fun i => linear (fun a => z (i,a)))


theorem moment (hn : 2 ≤ n) (P : σ → K) :
    ∃ (A : Type) (_ : Fintype A) (w : A → K) (x : A → Input n I K),
      ∑ a, w a = 1 ∧ ∀ (j : σ) (t : Finset (Fin n)), t = ∅ ∨ t = univ →
      ∀ (f : Input n I K → K), f ∈ tests t →
      ∑ a, w a * (node e (x a) j * f (x a)) = P j * ∑ a, w a * f (x a) := by
  obtain ⟨w, hw⟩ := quadrature e hn P
  let c : K := Fintype.card (Equiv.Perm (Fin n))
  have hpos : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨↥w.support × Equiv.Perm (Fin n),inferInstance,
    fun a => c⁻¹ * w a.1.val,fun a => permute a.2 a.1.val,?_,?_⟩
  · have ht := hw 1 (by simp)
    simp only [map_one,mul_one] at ht
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,← mul_assoc, show (Fintype.card (Equiv.Perm (Fin n)) : K) * c⁻¹ = 1 from mul_inv_cancel₀ hpos,one_mul]
    exact (sum_attach w.support w).trans ht
  intro j t ht f hf
  obtain ⟨a,ha,ea⟩ := symmetric hn e t ht f hf
  have hb := hw (X j*a) ((totalDegree_mul ..).trans (by rw [totalDegree_X]; omega))
  simp only [map_mul,eval_X] at hb
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [invariant, ← mul_sum,ea,mul_assoc]
  have he := hw a (by omega)
  rw [← sum_attach w.support] at he hb
  change c⁻¹ * (∑ i ∈ w.support.attach, w i.val * (node e i.val j * eval (node e i.val) a)) = P j * (c⁻¹ * ∑ i ∈ w.support.attach, w i.val * eval (node e i.val) a)
  rw [hb,he,mul_left_comm]

end
end PermPaper4Barriers.Slot
