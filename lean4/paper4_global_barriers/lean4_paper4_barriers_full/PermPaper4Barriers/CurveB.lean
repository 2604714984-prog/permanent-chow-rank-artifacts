module
public import PermPaper4Barriers.CurveCore

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
open Polynomial Matrix Finset
open scoped Classical
noncomputable section
namespace PermPaper4Barriers.Curve
@[expose] public section

/-! The nonconstant Curve B matrices. Reversing each slot allows one
specialization at zero instead of a determinant coefficient expansion. -/

abbrev Signs (n : ℕ) := Fin (n-1) → Bool
abbrev Masks (n : ℕ) := Fin (glynnG n)
abbrev Columns (n j : ℕ) := {J : Finset (Fin n) // J.card = j}

variable {n j : ℕ}

def masks (n : ℕ) : Signs n ≃ Masks n :=
  Equiv.ofBijective (fun s => ⟨signMask s, signMask_lt_glynnG s⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => signMask_injective (congrArg Fin.val h), by
        unfold Signs Masks
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, Fintype.card_fin]; rfl⟩)

theorem mask_value (a : Masks n) : signMask ((masks n).symm a) = a.val :=
  congrArg Fin.val ((masks n).apply_symm_apply a)

theorem exp_lt (i : Fin n) : curveAExp n i < glynnG n := by
  unfold curveAExp glynnG
  split_ifs with h
  · positivity
  · exact Nat.pow_lt_pow_right (by omega) (by omega)

variable (K : Type) [Field K]

def digit (a : Masks n) (c i : Fin n) : ℕ :=
  2^(signMask ((masks n).symm a) * i.val * n^c.val)

def revEntry (a : Masks n) (c i : Fin n) : K[X] :=
  (curveASign ((masks n).symm a) i : K[X]) * X^(glynnG n - curveAExp n i) + (digit a c i : K[X])

def revBlock (J : Finset (Fin n)) (w : Masks n → (J → Fin n)) :
    Matrix (Masks n) (Masks n) K[X] :=
  Matrix.of fun l a => ∏ c : J, revEntry K a c.val (w l c)

theorem revBlock_zero (J : Finset (Fin n)) (w : Masks n → (J → Fin n)) :
    (evalRingHom (0 : K)).mapMatrix (revBlock K J w) = curveBVandermondeMatrix K J w := by
  ext l a
  change evalRingHom (0 : K) (∏ c : J, revEntry K a c.val (w l c)) =
    ((2 ^ baseNEncode J (w l) : ℕ) : K)^a.val
  rw [map_prod]
  have he (c : J) :
      evalRingHom (0 : K) (revEntry K a c.val (w l c)) = (digit a c.val (w l c) : K) := by
    simp [revEntry,zero_pow (Nat.sub_pos_of_lt (exp_lt (w l c))).ne']
  simp_rw [he, digit, mask_value]
  simp only [Nat.cast_pow,Nat.cast_ofNat,prod_pow_eq_pow_sum, ← pow_mul]
  congr 1
  unfold baseNEncode
  rw [sum_mul]
  apply sum_congr rfl
  intro c _
  ring

def coeffB (a : Masks n) (c i : Fin n) : RatFunc K :=
  (curveASign ((masks n).symm a) i : RatFunc K) * RatFunc.X^(curveAExp n i)
    + RatFunc.X^(glynnG n) * (digit a c i : RatFunc K)

def blockB (J : Finset (Fin n)) (w : Masks n → (J → Fin n)) :
    Matrix (Masks n) (Masks n) (RatFunc K) :=
  Matrix.of fun l a => ∏ c : J, coeffB K a c.val (w l c)

theorem rev_scale (a : Masks n) (c i : Fin n) :
    (RatFunc.X : RatFunc K)^(glynnG n) *
      aeval (RatFunc.X⁻¹ : RatFunc K) (revEntry K a c i) = coeffB K a c i := by
  have h : (RatFunc.X : RatFunc K)^(glynnG n) *
      (RatFunc.X⁻¹ : RatFunc K)^(glynnG n - curveAExp n i) = RatFunc.X^(curveAExp n i) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ RatFunc.X_ne_zero),
      ← pow_add, Nat.add_sub_of_le (exp_lt i).le]
  simp only [revEntry, coeffB, map_add, map_mul, map_intCast, map_natCast, map_pow, aeval_X]
  rw [mul_add, mul_left_comm, h]

theorem actual_block_det [CharZero K] (J : Finset (Fin n)) (w : Masks n → (J → Fin n))
    (hw : Function.Injective w) : (blockB K J w).det ≠ 0 := by
  have h₀ : (revBlock K J w).det ≠ 0 := by
    intro h
    apply curveB_vandermonde_det_ne_zero K J w hw
    rw [← revBlock_zero, ← RingHom.map_det,h,map_zero]
  let φ : K[X] →ₐ[K] RatFunc K := aeval (RatFunc.X⁻¹ : RatFunc K)
  have hi : Function.Injective φ := by
    apply transcendental_iff_injective.mp
    exact fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  have e : blockB K J w =
      ((RatFunc.X : RatFunc K)^(glynnG n))^(Fintype.card J) • φ.mapMatrix (revBlock K J w) := by
    ext l a
    change (∏ c : J, coeffB K a c.val (w l c)) =
      _ * φ (∏ c : J, revEntry K a c.val (w l c))
    rw [map_prod]
    simp_rw [← rev_scale]
    rw [prod_mul_distrib,prod_const,card_univ]
  rw [e,det_smul,← AlgHom.map_det]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (pow_ne_zero _ RatFunc.X_ne_zero)))
    (fun h => h₀ (hi (h.trans (map_zero φ).symm)))

/-- A genuine slot of the polynomial border curve after extension to K(t). -/
def slot (a : Masks n) (c : Fin n) : MvPolynomial (Fin n × Fin n) (RatFunc K) :=
  MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveBSlot K n ((masks n).symm a) c)

def subproduct (J : Finset (Fin n)) (a : Masks n) :
    MvPolynomial (Fin n × Fin n) (RatFunc K) := ∏ c ∈ J, slot K a c

theorem parent (a : Masks n) : subproduct K univ a =
    MvPolynomial.map (algebraMap K[X] (RatFunc K)) (curveBParent K n ((masks n).symm a)) := by
  simp [subproduct,slot,curveBParent]

def test (J : Finset (Fin n)) (w : J → Fin n) : Fin n × Fin n → RatFunc K :=
  fun p => if h : p.2 ∈ J then if w ⟨p.2,h⟩ = p.1 then 1 else 0 else 0

theorem slot_eval (J : Finset (Fin n)) (w : J → Fin n) (a : Masks n) (c : Fin n) :
    MvPolynomial.eval (test K J w) (slot K a c) =
      if h : c ∈ J then coeffB K a c (w ⟨c,h⟩) else 0 := by
  simp only [slot,curveBSlot,curveASlot,map_add,map_sum,map_mul,MvPolynomial.map_C,
    MvPolynomial.map_X,MvPolynomial.eval_C,MvPolynomial.eval_X,map_intCast,map_natCast,map_pow,
    RatFunc.algebraMap_X]
  by_cases h : c ∈ J
  · simp [test,h,mul_ite,coeffB,digit]
    rw [sum_eq_single (w ⟨c,h⟩), sum_eq_single (w ⟨c,h⟩)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · simp
  · simp [test,h]

theorem eval_subproduct (J : Columns n j) (w : J.val → Fin n) (a : Masks n) (T : Columns n j) :
    MvPolynomial.eval (test K J.val w) (subproduct K T.val a) =
      if T = J then ∏ c : J.val, coeffB K a c.val (w c) else 0 := by
  rw [subproduct,map_prod]
  split_ifs with h
  · subst T
    rw [← prod_attach]
    exact prod_congr rfl fun c _ => (slot_eval K J.val w a c.val).trans (dite_eq_left c.property)
  · have hs : ¬ T.val ⊆ J.val := fun hs =>
      h (Subtype.ext (eq_of_subset_of_card_le hs (by rw [J.property,T.property])))
    obtain ⟨c,hc,hc'⟩ := not_subset.mp hs
    exact prod_eq_zero hc ((slot_eval K J.val w a c).trans (dite_eq_right hc'))

theorem independent [CharZero K] (hn : 4 ≤ n) (hj : j = halfR n ∨ j = halfH n) :
    LinearIndependent (RatFunc K)
      (fun p : Columns n j × Masks n => subproduct K p.1.val p.2) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf p
  obtain ⟨J,a⟩ := p
  obtain ⟨w,hw,-⟩ := curveB_central_block_full_rank K hn J.val (by rw [J.property]; exact hj)
  suffices h : blockB K J.val w *ᵥ (fun b => f (J,b)) = 0 by
    exact congrFun (eq_zero_of_mulVec_eq_zero (actual_block_det K J.val w hw) h) a
  funext l
  have he := congrArg (MvPolynomial.eval (test K J.val (w l))) hf
  rw [Fintype.sum_prod_type, map_sum, map_zero] at he
  simp only [map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,eval_subproduct,
    mul_ite,mul_zero] at he
  rw [sum_eq_single J] at he
  · simpa [blockB,mulVec,dotProduct,mul_comm] using he
  · intro i _ hi
    simp [hi]
  · simp

def layer (n j : ℕ) := Submodule.span (RatFunc K)
  (Set.range (fun p : Columns n j × Masks n => subproduct K p.1.val p.2))

theorem card_columns (n j : ℕ) : Fintype.card (Columns n j) = n.choose j := by
  unfold Columns
  rw [Fintype.card_subtype]
  have he : univ.filter (fun t : Finset (Fin n) => t.card = j) =
      powersetCard j (univ : Finset (Fin n)) := by ext; simp
  rw [he,card_powersetCard,card_univ,Fintype.card_fin]

theorem generic_rank [CharZero K] (hn : 4 ≤ n) (hj : j = halfR n ∨ j = halfH n) :
    Module.finrank (RatFunc K) (layer K n j) = glynnG n * centralD n := by
  rw [layer,finrank_span_eq_card (independent K hn hj), Fintype.card_prod,card_columns]
  unfold Masks
  rw [Fintype.card_fin,mul_comm]
  rcases hj with rfl|rfl
  · rfl
  · rw [choose_halfH_eq_centralD]

section Saturation

open MvPolynomial Module

variable {σ : Type} {K : Type} [Field K]

def generic (f : MvPolynomial σ K[X]) := MvPolynomial.map (algebraMap K[X] (RatFunc K)) f

def residue (f : MvPolynomial σ K[X]) := MvPolynomial.map (evalRingHom (0 : K)) f

theorem generic_scale (a : K[X]) (f : MvPolynomial σ K[X]) :
    generic (a • f) = algebraMap K[X] (RatFunc K) a • generic f := by
  simp only [generic,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.map_C]

theorem residue_scale (a : K[X]) (f : MvPolynomial σ K[X]) :
    residue (a • f) = Polynomial.eval 0 a • residue f := by
  simp [residue,MvPolynomial.smul_eq_C_mul]

variable (V : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K)))

/-- Integral polynomial lifts inside the generic space. -/
def lattice : Submodule K[X] (MvPolynomial σ K[X]) where
  carrier := {f | generic f ∈ V}
  zero_mem' := by simp [generic]
  add_mem' := by
    intro f g hf hg
    change generic (f + g) ∈ V
    unfold generic
    rw [map_add]
    exact V.add_mem hf hg
  smul_mem' := by
    intro a f hf
    change generic (a • f) ∈ V
    rw [generic_scale]
    exact V.smul_mem _ hf

def special : Submodule K (MvPolynomial σ K) :=
  Submodule.span K (Set.range (fun f : lattice V => residue f.val))

theorem finite_lattice [Finite σ] {j : ℕ}
    (h : V ≤ homogeneousSubmodule σ (RatFunc K) j) :
    Module.Finite K[X] (lattice V) := by
  have hi : lattice V ≤ homogeneousSubmodule σ K[X] j := by
    intro f hf
    have h' : (generic f).IsHomogeneous j := h hf
    intro d hd
    apply h'
    rw [generic, MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      hd
  have : IsNoetherianRing K[X] := Polynomial.isNoetherianRing
  have : IsNoetherian K[X] (homogeneousSubmodule σ K[X] j) :=
    isNoetherian_of_fg_of_noetherian _ (homogeneousSubmodule_fg ..)
  exact Module.Finite.of_injective (Submodule.inclusion hi) (Submodule.inclusion_injective hi)

theorem residue_kernel (f : lattice V) (hf : residue f.val = 0) :
    ∃ g : lattice V, f = (Polynomial.X : K[X]) • g := by
  have hd : MvPolynomial.C (Polynomial.X : K[X]) ∣ f.val := by
    apply (C_dvd_iff_map_hom_eq_zero (evalRingHom (0:K)) Polynomial.X _ _).mpr hf
    intro p
    rw [Polynomial.X_dvd_iff, coeff_zero_eq_eval_zero]
    rfl
  obtain ⟨g,hg⟩ := hd
  rw [← MvPolynomial.smul_eq_C_mul] at hg
  have hs : generic f.val ∈ V := f.property
  rw [hg,generic_scale,RatFunc.algebraMap_X] at hs
  have hv : generic g ∈ V := by
    have hq := V.smul_mem (RatFunc.X⁻¹ : RatFunc K) hs
    rw [smul_smul, inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul] at hq
    exact hq
  exact ⟨⟨g,hv⟩,Subtype.ext hg⟩

variable {d : ℕ} (b : Basis (Fin d) K[X] (lattice V))

theorem special_independent : LinearIndependent K (fun i => residue (b i).val) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let f : lattice V := ∑ i, Polynomial.C (a i) • b i
  have hf : residue f.val = 0 := by
    change residue ((lattice V).subtype (∑ i, Polynomial.C (a i) • b i)) = 0
    rw [map_sum]
    simp only [map_smul,Submodule.subtype_apply]
    unfold residue
    rw [map_sum]
    change ∑ i, residue (Polynomial.C (a i) • (b i).val) = 0
    simpa only [residue_scale,Polynomial.eval_C] using ha
  obtain ⟨g,hg⟩ := residue_kernel V f hf
  have hv := congrArg (fun x => b.repr x i) hg
  simp [f,map_sum, b.repr_self, Finsupp.single_apply] at hv
  have := congrArg (Polynomial.eval 0) hv
  simpa using this



theorem transport_independent {R L E F : Type} [CommRing R] [IsDomain R] [Field L]
    [Algebra R L] [IsFractionRing R L] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module L F] (φ : E → F) (hi : Function.Injective φ) (hz : φ 0 = 0)
    (ha₀ : ∀ m : ℕ, ∀ f : Fin m → E, φ (∑ i, f i) = ∑ i, φ (f i))
    (hs : ∀ a : R, ∀ e, φ (a • e) = algebraMap R L a • φ e)
    {d : ℕ} {v : Fin d → E} (hv : LinearIndependent R v) :
    LinearIndependent L (fun i => φ (v i)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  obtain ⟨c,hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) a
  choose g hg using hc
  simp only [Algebra.smul_def] at hg
  have hz : ∑ i, g i • v i = 0 := by
    apply hi
    rw [ha₀,hz]
    simp only [hs,hg,mul_smul,← smul_sum,ha,smul_zero]
  have hi' := hg i
  rw [Fintype.linearIndependent_iff.mp hv g hz i,map_zero] at hi'
  apply (mul_eq_zero.mp hi'.symm).resolve_left
  exact (map_ne_zero_iff _ (IsFractionRing.injective R L)).mpr (nonZeroDivisors.ne_zero c.property)


def genAdd : lattice V →+ MvPolynomial σ (RatFunc K) where
  toFun f := generic f.val
  map_zero' := by change generic (0 : MvPolynomial σ K[X]) = 0; simp [generic]
  map_add' := fun f g => map_add (MvPolynomial.map (algebraMap K[X] (RatFunc K))) f.val g.val

theorem generic_inj : Function.Injective (generic (σ := σ) (K := K)) :=
    MvPolynomial.map_injective (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective K[X] (RatFunc K))

theorem genAdd_inj : Function.Injective (genAdd V) :=
    fun _ _ h => Subtype.ext (generic_inj h)

theorem genAdd_scale (a : K[X]) (f : lattice V) :
    genAdd V (a • f) = algebraMap K[X] (RatFunc K) a • genAdd V f :=
  generic_scale a f.val

theorem generic_independent : LinearIndependent (RatFunc K) (fun i => generic (b i).val) :=
  transport_independent (v := fun i => b i) (R := K[X]) (L := RatFunc K)
    (fun f : lattice V => generic f.val)
    (fun _ _ h => Subtype.ext (generic_inj h))
    (by simp [generic])
    (by
      intro m f
      change generic ((lattice V).subtype (∑ i, f i)) = _
      rw [map_sum]
      exact map_sum (MvPolynomial.map (algebraMap K[X] (RatFunc K))) (fun i => (f i).val) univ)
    (fun a f => generic_scale a f.val) b.linearIndependent

theorem special_basis :
    special V = Submodule.span K (Set.range (fun i => residue (b i).val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    have he := congrArg (fun x => residue ((lattice V).subtype x)) (b.sum_repr f)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at he
    dsimp only
    rw [← he]
    unfold residue
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    change residue (_ • (b i).val) ∈ _
    rw [residue_scale]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)

theorem generic_basis :
    Submodule.span (RatFunc K) (Set.range (fun f : lattice V => generic f.val)) =
    Submodule.span (RatFunc K) (Set.range (fun i => generic (b i).val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    have he := congrArg (fun x => generic ((lattice V).subtype x)) (b.sum_repr f)
    simp only [map_sum,map_smul,Submodule.subtype_apply] at he
    dsimp only
    rw [← he]
    unfold generic
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    change generic (_ • (b i).val) ∈ _
    rw [generic_scale]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨b i,rfl⟩)

theorem saturated_rank [Finite σ] {j : ℕ}
    (h : V ≤ homogeneousSubmodule σ (RatFunc K) j)
    (hg : V = Submodule.span (RatFunc K) (Set.range (fun f : lattice V => generic f.val))) :
    finrank K (special V) = finrank (RatFunc K) V := by
  have := finite_lattice V h
  obtain ⟨m,c⟩ := Module.basisOfFiniteTypeTorsionFree' (R := K[X]) (M := lattice V)
  have he := hg.trans (generic_basis V c)
  rw [special_basis V c,finrank_span_eq_card (special_independent V c)]
  exact (congrArg (fun W : Submodule (RatFunc K) (MvPolynomial σ (RatFunc K)) =>
    finrank (RatFunc K) W) he).trans (finrank_span_eq_card (generic_independent V c)) |>.symm

end Saturation

theorem slot_formula (a : Masks n) (c : Fin n) :
    slot K a c = ∑ i : Fin n, MvPolynomial.C (coeffB K a c i) * MvPolynomial.X (i,c) := by
  simp only [slot,curveBSlot,curveASlot,map_add,map_sum,map_mul,MvPolynomial.map_C,
    MvPolynomial.map_X,map_intCast,map_natCast,map_pow, RatFunc.algebraMap_X,
    coeffB,digit, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem layer_homogeneous (n j : ℕ) : layer K n j ≤
    MvPolynomial.homogeneousSubmodule (Fin n × Fin n) (RatFunc K) j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨J,a⟩,rfl⟩
  have h (c : Fin n) : (slot K a c).IsHomogeneous 1 := by
    rw [slot_formula]
    exact MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      (MvPolynomial.isHomogeneous_X _ _).C_mul _
  change (subproduct K J.val a).IsHomogeneous j
  simpa [subproduct,J.property] using MvPolynomial.IsHomogeneous.prod J.val
    (slot K a) (fun _ => 1) (fun c _ => h c)

theorem layer_lifts (n j : ℕ) :
    layer K n j = Submodule.span (RatFunc K)
      (Set.range (fun f : lattice (layer K n j) => generic f.val)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,a⟩,rfl⟩
    apply Submodule.subset_span
    let g := ∏ c ∈ J.val, curveBSlot K n ((masks n).symm a) c
    have he : generic g = subproduct K J.val a := by simp [generic,g,slot,subproduct]
    have hg : g ∈ lattice (layer K n j) := by
      change generic g ∈ layer K n j
      rw [he]
      exact Submodule.subset_span ⟨(J,a),rfl⟩
    exact ⟨⟨g,hg⟩,he⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact f.property

def flatZ (n j : ℕ) := Module.finrank K (special (layer K n j))

theorem flat_rank [CharZero K] (hn : 4 ≤ n) (hj : j = halfR n ∨ j = halfH n) :
    flatZ K n j = glynnG n * centralD n :=
  (saturated_rank _ (layer_homogeneous K n j) (layer_lifts K n j)).trans (generic_rank K hn hj)

def parentH (n j : ℕ) (a : Masks n) := Module.finrank (RatFunc K)
  (Submodule.span (RatFunc K) (Set.range (fun J : Columns n j => subproduct K J.val a)))

theorem parent_rank [CharZero K] (hn : 4 ≤ n) (a : Masks n) :
    parentH K n (halfR n) a = centralD n := by
  have h := (independent K hn (Or.inl rfl : halfR n = halfR n ∨ halfR n = halfH n)).comp
    (fun J => (J,a)) (fun _ _ e => congrArg Prod.fst e)
  exact (finrank_span_eq_card h).trans (card_columns _ _)

def flatDefect (n : ℕ) : ℤ :=
  (∑ a : Masks n, (parentH K n (halfR n) a : ℤ)) + (centralD n : ℤ)^2 -
    flatZ K n (halfR n) - flatZ K n (halfH n)

theorem curveB_negative [CharZero K] (hn : 4 ≤ n) :
    flatDefect K n = centralFlatSlack n ∧ flatDefect K n < 0 := by
  suffices he : flatDefect K n = centralFlatSlack n from
    ⟨he,he.trans_lt (centralFlatSlack_neg hn)⟩
  unfold flatDefect centralFlatSlack
  simp_rw [parent_rank K hn]
  rw [flat_rank K hn (Or.inl rfl), flat_rank K hn (Or.inr rfl),sum_const,card_univ]
  unfold Masks
  rw [Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  ring

theorem slot_derivative (a : Masks n) (i c d : Fin n) :
    MvPolynomial.pderiv (i,c) (slot K a d) =
      if c = d then MvPolynomial.C (coeffB K a c i) else 0 := by
  simp only [slot_formula,map_sum,MvPolynomial.pderiv_C_mul,MvPolynomial.pderiv_X,
    Pi.single_apply,Prod.mk.injEq]
  by_cases h : c = d
  · subst d
    rw [sum_eq_single i]
    · simp
    · intro z _ hz; simp [hz]
    · simp
  · simp [h,Ne.symm h]

theorem subproduct_derivative (a : Masks n) (i c : Fin n) (J : Finset (Fin n)) :
    MvPolynomial.pderiv (i,c) (subproduct K J a) =
      if c ∈ J then MvPolynomial.C (coeffB K a c i) * subproduct K (J.erase c) a else 0 := by
  induction J using Finset.induction_on with
  | empty => simp [subproduct]
  | @insert d J hd ih =>
    have he : subproduct K (insert d J) a = slot K a d * subproduct K J a :=
      prod_insert hd
    rw [he,MvPolynomial.pderiv_mul,slot_derivative,ih]
    by_cases h : c = d
    · subst d; simp [hd]
    · rw [erase_insert_of_ne (Ne.symm h)]
      by_cases hj : c ∈ J
      · simp [h,hj,subproduct,prod_insert (show d ∉ J.erase c by simp [hd]),mul_left_comm]
      · simp [h,hj]

theorem row_zero_nonzero (a : Masks n) (c : Fin n) (hn : 0 < n) :
    coeffB K a c ⟨0,hn⟩ ≠ 0 := by
  have h : (RatFunc.X : RatFunc K) ^ glynnG n + 1 ≠ 0 := by
    intro hz
    have he : aeval (RatFunc.X : RatFunc K) ((X : K[X])^glynnG n + 1) = 0 := by simpa using hz
    have hp := transcendental_iff_injective.mp RatFunc.transcendental_X (he.trans (map_zero _).symm)
    have hg : 0 < glynnG n := by unfold glynnG; positivity
    have := congrArg (Polynomial.eval 0) hp
    simp [zero_pow hg.ne'] at this
  simpa [coeffB,curveAExp,curveASign,digit,add_comm] using h

def parentSpace (a : Masks n) (j : ℕ) := Submodule.span (RatFunc K)
  (Set.range (fun J : Columns n j => subproduct K J.val a))

theorem derivative_layer (a : Masks n) (hj : j < n) :
    Submodule.span (RatFunc K) (Set.range (fun p : Columns n (j+1) × Fin n × Fin n =>
      MvPolynomial.pderiv p.2 (subproduct K p.1.val a))) = parentSpace K a j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨J,i,c⟩,rfl⟩
    dsimp only
    rw [subproduct_derivative]
    split_ifs with h
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨⟨J.val.erase c, by rw [card_erase_of_mem h,J.property]; omega⟩, rfl⟩)
    · exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    rintro _ ⟨J,rfl⟩
    obtain ⟨c,_,hc⟩ := exists_mem_notMem_of_card_lt_card
      (show J.val.card < (univ : Finset (Fin n)).card by rw [J.property,card_univ,Fintype.card_fin]; exact hj)
    let T : Columns n (j+1) := ⟨insert c J.val,by rw [card_insert_of_notMem hc,J.property]⟩
    let i : Fin n := ⟨0,by omega⟩
    have hn : coeffB K a c i ≠ 0 := row_zero_nonzero K a c i.isLt
    have he : subproduct K J.val a =
        (coeffB K a c i)⁻¹ • MvPolynomial.pderiv (i,c) (subproduct K T.val a) := by
      rw [subproduct_derivative, ite_eq_left (show c ∈ T.val from mem_insert_self _ _),
        ← MvPolynomial.smul_eq_C_mul,smul_smul,inv_mul_cancel₀ hn,one_smul]
      simp [T, hc]
    dsimp only
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(T,i,c),rfl⟩)

theorem parentSpace_top (a : Masks n) : parentSpace K a n =
    Submodule.span (RatFunc K) {(MvPolynomial.map (algebraMap K[X] (RatFunc K))
      (curveBParent K n ((masks n).symm a)))} := by
  unfold parentSpace
  congr 1
  rw [← parent]
  ext p
  constructor
  · rintro ⟨J,rfl⟩
    have hj : J.val = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,Fintype.card_fin,J.property])
    simp [hj]
  · rintro (h : p = _)
    exact ⟨⟨univ,by simp⟩,h.symm⟩

end
end PermPaper4Barriers.Curve

