module
public import PermExit4.Variety

@[expose] public section
noncomputable section
open Finset Module MvPolynomial
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}

/-- Pick one word for each represented exponent vector. -/
def representative (d : Grid n →₀ ℕ) : Index n :=
  if h : ∃ q : Index n, degreeOf (cells q) = d then h.choose else (id,id)

theorem representative_degree (d : Grid n →₀ ℕ)
    (hd : d ∈ univ.image (fun q : Index n => degreeOf (cells q))) :
    degreeOf (cells (representative d)) = d := by
  obtain ⟨q,_,rfl⟩ := mem_image.mp hd
  have h : ∃ r : Index n, degreeOf (cells r) = degreeOf (cells q) := ⟨q,rfl⟩
  rw [representative,dite_eq_left h]
  exact h.choose_spec

def readCoeffs : MvPolynomial (Grid n) K →ₗ[K] Coeff K n where
  toFun := coefficients
  map_add' p q := by ext; simp [coefficients]
  map_smul' a p := by ext; simp [coefficients]

/-- Count equal exponent vectors once, even when many ordered words coincide. -/
def restore : Coeff K n →ₗ[K] MvPolynomial (Grid n) K where
  toFun v := ∑ d ∈ univ.image (fun q : Index n => degreeOf (cells q)), monomial d (v (representative d))
  map_add' a b := by simp [sum_add_distrib]
  map_smul' a b := by simp only [RingHom.id_apply,Pi.smul_apply, map_smul, Finset.smul_sum]

theorem restore_word (w : Fin n → Grid n) :
    restore (readCoeffs (word K w)) = word K w := by
  have hw : degreeOf w ∈ univ.image (fun q : Index n => degreeOf (cells q)) :=
    mem_image.mpr ⟨(Prod.fst ∘ w,Prod.snd ∘ w),mem_univ _,rfl⟩
  rw [word_monomial]
  simp only [restore,readCoeffs,LinearMap.coe_mk,AddHom.coe_mk,coefficients,coeff_monomial]
  rw [sum_eq_single_of_mem _ hw]
  · simp [representative_degree _ hw]
  · intro d hd hne
    simp [representative_degree _ hd, Ne.symm hne]

theorem restore_ordinary (s : Slots K (Grid n) n) :
    restore (readCoeffs (ordinary s)) = ordinary s := by
  rw [expand_ordinary]
  simp only [map_sum,map_smul,restore_word]

theorem restore_target : restore (target K n) = permanent K n := by
  rw [← physical_target]
  change restore (readCoeffs (permanent K n)) = _
  simp only [permanent,map_sum,restore_word]

def normalizedSeed (s : Slots K (Grid n) n) (c : K) (m : ℕ) (x : Torus K n) :=
  ((m : K) * c * ↑(∏ i, x.1 i) * ↑(∏ i, x.2 i))⁻¹ • ordinary (scaleSlots x s)

theorem restore_seed (s : Slots K (Grid n) n) (c : K) (m : ℕ) (x : Torus K n) :
    restore (normalize (coefficients (ordinary s)) c m x) = normalizedSeed s c m x := by
  rw [scale_normalize, ← physical_scaling]
  unfold normalizedSeed
  change restore (readCoeffs (((m : K) * c * ↑(∏ i, x.1 i) * ↑(∏ i, x.2 i))⁻¹ • ordinary (scaleSlots x s))) = _
  rw [map_smul,map_smul,restore_ordinary]

/-- Push the very same weights through a linear transformation of the output. -/
theorem map_witness {Y V Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup Z] [Module K Z]
    {φ : Y → V} {P : V} {U : Set (Fin m → Y)} (L : V →ₗ[K] Z)
    (h : Witness K φ P U) :
    ∃ s μ, Balanced K (L ∘ φ) (L P) s μ ∧
      s.card ≤ ((2*m-1) * finrank K (hull K φ)).descFactorial m ∧ ∀ y ∈ s, y ∈ U := by
  obtain ⟨s,μ,⟨h1,h2⟩,hc,hu⟩ := h
  refine ⟨s,μ,⟨h1,?_⟩,hc,hu⟩
  intro i a
  have e := congrArg L (h2 i a)
  simpa only [map_sum,map_smul,map_zero,residual,map_sub,Function.comp_apply] using e

/-- The normalized family with the original variables and all coefficients. -/
theorem physical_separation [CharZero K] (s : Slots K (Grid (n+1)) (n+1)) {c : K}
    (hs : supported (coefficients (ordinary s)) c)
    (hm : 0 < m) (ht : m < 2^n) {U : Set (Fin m → Torus K (n+1))}
    (hu : Patch (torusRing K (n+1)) U) :
    Witness K (normalizedSeed s c m) (permanent K (n+1)) U ∧
    NoIdentity K (normalizedSeed s c m) (permanent K (n+1)) U true ∧
    (∀ y : Fin m → Torus K (n+1), ∑ i, normalizedSeed s c m (y i) ≠ permanent K (n+1)) ∧
    ∀ (x : Fin m → Torus K (n+1)) (q : Index (n+1)), matching q →
      coefficients (∑ i, normalizedSeed s c m (x i)) q = 1 := by
  let F := coefficients (ordinary s)
  have hv (x : Torus K (n+1)) : readCoeffs (normalizedSeed s c m x) = normalize F c m x := by
    rw [scale_normalize]
    exact physical_scaling x s _
  have hw (x : Fin m → Torus K (n+1)) :
      coefficients (∑ i, normalizedSeed s c m (x i)) = ∑ i, normalize F c m (x i) := by
    change readCoeffs (∑ i, normalizedSeed s c m (x i)) = _
    simp_rw [map_sum,hv]
  obtain ⟨h,_,hn,ha⟩ := strict_separation hs hm ht hu
  have hfin : Module.Finite K (hull K (normalizedSeed s c m)) := by
    apply finite_expansion _ (word K (n := n+1) (σ := Grid (n+1)))
    intro x
    refine ⟨fun w => ((m : K) * c * ↑(∏ i, x.1 i) * ↑(∏ i, x.2 i))⁻¹ *
      ∏ i, scaleSlots x s i (w i),?_⟩
    simp [normalizedSeed,expand_ordinary,Finset.smul_sum,mul_smul]
  let L := (LinearMap.id (R := K) (M := K)).prodMap (readCoeffs (K := K) (n := n+1))
  have hl : hull K (normalize F c m) ≤ (hull K (normalizedSeed s c m)).map L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,Submodule.subset_span (Set.mem_range_self x),Prod.ext rfl (hv x)⟩
  have hr := (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)
  obtain ⟨t,μ,hb,hc,hU⟩ := map_witness restore h
  rw [restore_target,show restore ∘ normalize F c m = normalizedSeed s c m from
    funext (restore_seed s c m)] at hb
  have hwit : Witness K (normalizedSeed s c m) (permanent K (n+1)) U := by
    refine ⟨t,μ,hb,hc.trans ?_,hU⟩
    exact Nat.descFactorial_le _ (Nat.mul_le_mul_left _ hr)
  refine ⟨hwit,no_identity hwit true,?_,?_⟩
  · intro x e
    apply hn x
    rw [← hw,e,physical_target]
  · intro x q hq
    rw [hw]
    exact ha x q hq

end PermExit4
