module

public import PermR90P5Border.ValuationLattice
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! One-parameter degeneration over a second valuation ring. The new parameter tends
to zero more slowly than every nonzero element of the old maximal ideal. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Module LinearMap Finset

universe u v w
variable {F : Type u} {k : Type v} {K : Type w} [Field F] [Field k] [Field K]
    (O : ValuationSubring F) (π : O →+* k) (onto : Function.Surjective π)

namespace Slow
open Polynomial

variable (H : Polynomial O →+* K)

/-- A Laurent polynomial specialized first along the old place and then at zero.
A representative may have poles as long as their coefficients vanish at the old place. -/
def Jet (z : K) (c : k) : Prop :=
  ∃ (n : ℕ) (p : Polynomial O) (q : Polynomial k),
    z * (H X)^n = H p ∧ p.map π = X^n * q ∧ q.eval 0 = c

variable {O π H} {x y : K} {c d : k}

theorem Jet.unique (hH : Function.Injective H) (hx : Jet O π H x c)
    (hy : Jet O π H x d) : c = d := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := hx
  obtain ⟨m, u, v, hu, hv, rfl⟩ := hy
  have he : p * X^m = u * X^n := by
    apply hH
    rw [_root_.map_mul, _root_.map_mul, _root_.map_pow, _root_.map_pow, ← hp, ← hu]
    ring
  have ht := congrArg (Polynomial.map π) he
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_X, hq, hv] at ht
  have hqv : q = v := by
    apply mul_left_cancel₀ (pow_ne_zero (n+m) (X_ne_zero (R := k)))
    rw [pow_add]
    exact (show _ = X^n * q * X^m by ring).trans (ht.trans (by ring))
  rw [hqv]

theorem Jet.const (a : O) : Jet O π H (H (C a)) (π a) :=
  ⟨0, C a, C (π a), by simp, by simp, by simp⟩

theorem Jet.zero : Jet O π H 0 0 := by
  simpa only [_root_.map_zero] using (Jet.const (H := H) (π := π) 0)

theorem Jet.one : Jet O π H 1 1 := by
  simpa only [_root_.map_one] using (Jet.const (H := H) (π := π) 1)

theorem Jet.neg (h : Jet O π H x c) : Jet O π H (-x) (-c) := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := h
  exact ⟨n, -p, -q, by simp [hp], by simp [hq], by simp⟩

theorem Jet.add (hx : Jet O π H x c) (hy : Jet O π H y d) : Jet O π H (x+y) (c+d) := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := hx
  obtain ⟨m, u, v, hu, hv, rfl⟩ := hy
  refine ⟨n+m, p * X^m + u * X^n, q+v, ?_, ?_, by simp⟩
  · rw [pow_add, _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_pow,
      _root_.map_pow, ← hp, ← hu]
    ring
  · rw [pow_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, map_X, hq, hv]
    ring

theorem Jet.mul (hx : Jet O π H x c) (hy : Jet O π H y d) : Jet O π H (x*y) (c*d) := by
  obtain ⟨n, p, q, hp, hq, rfl⟩ := hx
  obtain ⟨m, u, v, hu, hv, rfl⟩ := hy
  refine ⟨n+m, p*u, q*v, ?_, ?_, by simp⟩
  · rw [pow_add, _root_.map_mul, ← hp, ← hu]; ring
  · rw [pow_add, Polynomial.map_mul, hq, hv]; ring

variable (O π H)

def regular : Subring K where
  carrier := {x | ∃ c, Jet O π H x c}
  zero_mem' := ⟨0, Jet.zero⟩
  one_mem' := ⟨1, Jet.one⟩
  neg_mem' := by
    rintro _ ⟨c, hc⟩
    exact ⟨-c, hc.neg⟩
  add_mem' := by
    rintro _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d,hc.add hd⟩
  mul_mem' := by
    rintro _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c*d,hc.mul hd⟩

def valueAt (x : regular O π H) : k := (show ∃ c, Jet O π H x c from x.property).choose

theorem valueAt_spec (x : regular O π H) : Jet O π H x (valueAt O π H x) :=
  (show ∃ c, Jet O π H x c from x.property).choose_spec

def value (hH : Function.Injective H) : regular O π H →+* k where
  toFun := valueAt O π H
  map_zero' := Jet.unique hH (valueAt_spec O π H _) Jet.zero
  map_one' := Jet.unique hH (valueAt_spec O π H _) Jet.one
  map_add' x y := Jet.unique hH (valueAt_spec O π H _)
    ((valueAt_spec O π H x).add (valueAt_spec O π H y))
  map_mul' x y := Jet.unique hH (valueAt_spec O π H _)
    ((valueAt_spec O π H x).mul (valueAt_spec O π H y))

include onto in
theorem value_surjective (hH : Function.Injective H) :
    Function.Surjective (value O π H hH) := by
  intro c
  obtain ⟨a, rfl⟩ := onto c
  let b : regular O π H := ⟨H (C a), π a, Jet.const a⟩
  exact ⟨b, Jet.unique hH (valueAt_spec O π H b) (Jet.const a)⟩

/-- An extension of a residue map from a possibly nonlocal subring of a field. -/
theorem dominates (A : Subring K) (σ : A →+* k) (hs : Function.Surjective σ) :
    ∃ (V : ValuationSubring K) (e : k →+* IsLocalRing.ResidueField V),
      ∀ x : A, ∃ y : V, (y : K) = (x : K) ∧ IsLocalRing.residue V y = e (σ x) := by
  obtain ⟨V, hA, hV⟩ := (RingHom.ker σ).image_subset_nonunits_valuationSubring
    (RingHom.ker_ne_top σ)
  let g : A →+* IsLocalRing.ResidueField V :=
    (IsLocalRing.residue V).comp (Subring.inclusion hA)
  have le : RingHom.ker σ ≤ RingHom.ker g := by
    intro x hx
    have hn := hV ⟨x, hx, rfl⟩
    rw [← ValuationSubring.image_maximalIdeal] at hn
    obtain ⟨y, hy, he⟩ := hn
    have hxy : (Subring.inclusion hA x : V) = y := Subtype.ext he.symm
    rw [RingHom.mem_ker]
    change IsLocalRing.residue V (Subring.inclusion hA x) = 0
    exact (IsLocalRing.residue_eq_zero_iff _).mpr (hxy.symm ▸ hy)
  exact ⟨V, σ.liftOfSurjective hs ⟨g, le⟩, fun x =>
    ⟨Subring.inclusion hA x, rfl, (σ.liftOfSurjective_comp_apply hs ⟨g, le⟩ x).symm⟩⟩

theorem jet_ratio (hH : Function.Injective H) (x : O) (a b : ℕ)
    (h : b ≤ a ∨ π x = 0) :
    Jet O π H (H (C x) * H X ^ a / H X ^ b) (if a = b then π x else 0) := by
  have ht : H X ≠ 0 := fun h0 => X_ne_zero (hH (h0.trans (_root_.map_zero H).symm))
  refine ⟨b, C x * X ^ a, C (π x) * X ^ (a-b), ?_, ?_, ?_⟩
  · rw [div_mul_cancel₀ _ (pow_ne_zero _ ht), _root_.map_mul, _root_.map_pow]
  · rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
    rcases h with hab | hz
    · rw [← mul_assoc, mul_comm (X ^ b), mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
    · simp [hz]
  · by_cases he : a = b
    · simp [he]
    rcases h with hab | hz
    · simp [he, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hab (Ne.symm he))]
    · simp [hz]

end Slow

/-- The new parameter tends to zero while all old infinitesimals vanish even after
division by an arbitrary power of it. One parameter is used for all subspaces. -/
structure SlowParameter (K : Type w) [Field K] where
  incl : F →+* K
  t : K
  ne : t ≠ 0
  ring : ValuationSubring K
  res : k →+* IsLocalRing.ResidueField ring
  ratio : ∀ (x : O) (a b : ℕ), b ≤ a ∨ π x = 0 →
    ∃ y : ring, (y : K) = incl x * t^a / t^b ∧
      IsLocalRing.residue ring y = res (if a = b then π x else 0)

open Polynomial in
include onto in
theorem slowParameter_explicit :
    ∃ p : SlowParameter O π (FractionRing (Polynomial F)),
      p.incl = (algebraMap (Polynomial F) _).comp Polynomial.C ∧
        p.t = algebraMap (Polynomial F) _ Polynomial.X := by
  let L := FractionRing (Polynomial F)
  let f := algebraMap (Polynomial F) L
  let H := f.comp (Polynomial.mapRingHom O.subtype)
  have hH : Function.Injective H :=
    (IsFractionRing.injective (Polynomial F) L).comp (Polynomial.map_injective _ O.subtype_injective)
  obtain ⟨V, e, he⟩ := Slow.dominates _ (Slow.value O π H hH) (Slow.value_surjective O π onto H hH)
  refine ⟨⟨f.comp C, H X, ?_, V, e, ?_⟩, rfl, ?_⟩
  · intro hz
    exact X_ne_zero (hH (hz.trans (_root_.map_zero H).symm))
  · intro x a b h
    have hj := Slow.jet_ratio O π H hH x a b h
    let z : Slow.regular O π H := ⟨_, _, hj⟩
    obtain ⟨y, hy, hr⟩ := he z
    refine ⟨y, ?_, hr.trans (congrArg e (Slow.Jet.unique hH (Slow.valueAt_spec O π H z) hj))⟩
    rw [hy]
    change f (Polynomial.map O.subtype (C x)) * (H X)^a / (H X)^b = _
    rw [map_C]
    rfl

  · change f (Polynomial.map O.subtype X) = _
    rw [map_X]

include onto in
theorem slowParameter_exists :
    Nonempty (SlowParameter O π (FractionRing (Polynomial F))) :=
  ⟨(slowParameter_explicit O π onto).choose⟩

variable {O π} {α : Type*}

include onto in
theorem weighted_pivot [Fintype α] (w : α → ℕ)
    {E : Submodule F (α → F)} (h : E ≠ ⊥) :
    ∃ (i : α) (v : α → O), (fun j => (v j : F)) ∈ E ∧ v i = 1 ∧
      ∀ j, w i ≤ w j ∨ π (v j) = 0 := by
  classical
  obtain ⟨i, z, hz, hi⟩ := integral_pivot O h
  let s := univ.filter (fun j => π (z j) ≠ 0)
  have hs : s.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi, map_one]; exact one_ne_zero⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_min_image s w hs
  have hunit : IsUnit (z a) := by
    by_contra hn
    have hmem : z a ∈ IsLocalRing.maximalIdeal O := hn
    rw [← IsLocalRing.ker_eq_maximalIdeal π onto] at hmem
    exact (mem_filter.mp ha).2 hmem
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hunit
  refine ⟨a, b • z, E.smul_mem (b : F) hz, ?_, ?_⟩
  · exact (mul_comm _ _).trans hb
  · intro j
    by_cases hj : π (z j) = 0
    · right
      change π (b * z j) = 0
      rw [map_mul, hj, mul_zero]
    · exact Or.inl (hmin _ (mem_filter.mpr ⟨mem_univ _, hj⟩))

namespace SlowParameter
open IsLocalRing
variable (p : SlowParameter O π K)

/-- Diagonal action on a coordinate vector, after extending scalars. -/
def scale (w : α → ℕ) (x : α → F) : α → K := fun j => p.incl (x j) * p.t^(w j)

/-- Scalar-extended translate of a subspace. -/
def move (w : α → ℕ) (E : Submodule F (α → F)) : Submodule K (α → K) :=
  Submodule.span K (p.scale w '' (E : Set (α → F)))

theorem mem_move {E : Submodule F (α → F)} (w : α → ℕ) {x : α → F} (hx : x ∈ E) :
    p.scale w x ∈ p.move w E :=
  Submodule.subset_span ⟨x, hx, rfl⟩

theorem move_mono (w : α → ℕ) {E E' : Submodule F (α → F)} (h : E ≤ E') :
    p.move w E ≤ p.move w E' :=
  Submodule.span_mono (Set.image_mono h)

@[simp] theorem move_bot (w : α → ℕ) : p.move w ⊥ = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  change x ∈ (⊥ : Submodule F (α → F)) at hx
  rw [Submodule.mem_bot] at hx
  change p.scale w x ∈ (⊥ : Submodule K (α → K))
  rw [Submodule.mem_bot, hx]
  funext j
  simp [scale]

/-- Intersecting with the pivot hyperplane commutes with scalar extension and
diagonal translation, once one has a generic point at that pivot. -/
theorem move_drop {E : Submodule F (α → F)} (w : α → ℕ) (i : α) {v : α → F}
    (hv : v ∈ E) (hi : v i = 1) :
    p.move w (E ⊓ ker (LinearMap.proj i)) = p.move w E ⊓ ker (LinearMap.proj i) := by
  apply le_antisymm
  · refine le_inf (p.move_mono w inf_le_left) ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have hz : x i = 0 := LinearMap.mem_ker.mp hx.2
    change p.incl (x i) * p.t^(w i) = 0
    rw [hz, map_zero, zero_mul]
  · rintro x ⟨hx, hx0⟩
    let N := E ⊓ ker (LinearMap.proj i)
    let L := p.move w N
    let f : (α → K) →ₗ[K] (α → K) :=
      LinearMap.id - (LinearMap.proj i).smulRight ((p.t^(w i))⁻¹ • p.scale w v)
    have he : p.move w E ≤ L.comap f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      have hN : y - y i • v ∈ N := by
        refine ⟨E.sub_mem hy (E.smul_mem _ hv), mem_ker.mpr ?_⟩
        change y i - y i * v i = 0
        rw [hi, mul_one, sub_self]
      have hfy : f (p.scale w y) = p.scale w (y - y i • v) := by
        funext j
        change p.scale w y j - p.scale w y i * ((p.t^(w i))⁻¹ * p.scale w v j) = _
        simp only [scale, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
        rw [← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero _ p.ne)]
        ring
      exact Submodule.mem_comap.mpr (hfy.symm ▸ p.mem_move w hN)
    have hf : f x = x := by
      have hz : x i = 0 := mem_ker.mp hx0
      change x - x i • _ = x
      rw [hz, zero_smul, sub_zero]
    exact hf ▸ (Submodule.mem_comap.mp (he hx))

theorem move_pivot {E : Submodule F (α → F)} (w : α → ℕ) {i : α} {v : α → O}
    (hv : (fun j => (v j : F)) ∈ E) (hi : v i = 1)
    (hm : ∀ j, w i ≤ w j ∨ π (v j) = 0) :
    ∃ z : α → p.ring, (fun j => (z j : K)) ∈ p.move w E ∧ z i = 1 ∧
      ∀ j, w j ≠ w i → residue p.ring (z j) = 0 := by
  choose z hz hr using fun j => p.ratio (v j) (w j) (w i) (hm j)
  refine ⟨z, ?_, ?_, ?_⟩
  · have he : (fun j => (z j : K)) = (p.t^(w i))⁻¹ • p.scale w (fun j => (v j : F)) := by
      funext j
      rw [hz, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
      rfl
    rw [he]
    exact (p.move w E).smul_mem _ (p.mem_move w hv)
  · apply Subtype.ext
    rw [hz, hi, show ((1 : O) : F) = 1 from rfl, map_one, one_mul,
      div_self (pow_ne_zero _ p.ne)]
    rfl
  · intro j hj
    rw [hr]; simp [hj]

/-- The saturated special fiber of a diagonal translate. -/
def limit (w : α → ℕ) (E : Submodule F (α → F)) :
    Submodule (ResidueField p.ring) (α → ResidueField p.ring) :=
  special p.ring (residue p.ring) residue_surjective (p.move w E)

include onto in
/-- The new special fiber is simultaneously invariant under *every* diagonal
operator constant on weight classes, including the projectors onto single weights.
This applies to arbitrary spaces over the original field with no choice of a chart. -/
theorem limit_fixed [Fintype α] (w : α → ℕ) (E : Submodule F (α → F))
    (d : ℕ → ResidueField p.ring) (x : α → ResidueField p.ring) (hx : x ∈ p.limit w E) :
    (fun i => d (w i) * x i) ∈ p.limit w E := by
  induction hn : finrank F E using Nat.strong_induction_on generalizing E x with
  | ind n ih =>
    by_cases he : E = ⊥
    · subst E
      simp only [limit, move_bot, special_bot, Submodule.mem_bot] at hx ⊢
      rw [hx]
      funext j
      simp
    obtain ⟨i,v,hv,hi,hm⟩ := weighted_pivot onto w he
    obtain ⟨z,hz,hi',hm'⟩ := p.move_pivot w hv hi hm
    let N := E ⊓ ker (LinearMap.proj i)
    have hN : finrank F N + 1 = n :=
      (drop_dimension E i hv (congrArg O.subtype hi)).trans hn
    let u : α → ResidueField p.ring := fun j => residue p.ring (z j)
    have hu : u ∈ p.limit w E := ⟨z, hz, rfl⟩
    have hN' : p.limit w N = p.limit w E ⊓ ker (LinearMap.proj i) := by
      unfold limit N
      rw [p.move_drop w i hv (congrArg O.subtype hi),
        special_drop _ _ _ _ i hz hi']
    have hx' : x - x i • u ∈ p.limit w N := by
      rw [hN']
      refine ⟨(p.limit w E).sub_mem hx ((p.limit w E).smul_mem _ hu), mem_ker.mpr ?_⟩
      change x i - x i * residue p.ring (z i) = 0
      rw [hi', map_one, mul_one, sub_self]
    have h := ih _ (show finrank F N < n by omega) N _ hx' rfl
    rw [hN'] at h
    have hsum := (p.limit w E).add_mem h.1 ((p.limit w E).smul_mem (d (w i) * x i) hu)
    convert hsum using 1
    funext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hj : w j = w i
    · rw [hj]; ring
    · rw [show u j = 0 from hm' j hj]; ring

/-- Scalar extension and diagonal translation preserve the dimension. -/
theorem finrank_move [Fintype α] (w : α → ℕ) (E : Submodule F (α → F)) :
    finrank K (p.move w E) = finrank F E := by
  induction hn : finrank F E using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases he : E = ⊥
    · rw [← hn, he, move_bot, finrank_bot, finrank_bot]
    obtain ⟨i, v, hv, hi⟩ := integral_pivot O he
    let N := E ⊓ ker (LinearMap.proj i)
    have hN : finrank F N + 1 = n :=
      (drop_dimension E i hv (congrArg O.subtype hi)).trans hn
    have hm := (p.move w E).smul_mem (p.t^(w i))⁻¹ (p.mem_move w hv)
    have hdim := drop_dimension _ i hm (by
      simp only [Pi.smul_apply, smul_eq_mul, scale, hi, show ((1 : O) : F) = 1 from rfl,
        map_one, one_mul, inv_mul_cancel₀ (pow_ne_zero _ p.ne)])
    rw [← hdim, ← p.move_drop w i hv (congrArg O.subtype hi),
      ih _ (show finrank F N < n by omega) N rfl]
    exact hN

theorem finrank_limit [Fintype α] (w : α → ℕ) (E : Submodule F (α → F)) :
    finrank (ResidueField p.ring) (p.limit w E) = finrank F E :=
  (finrank_special _ _ _ _).trans (p.finrank_move w E)


include onto in
/-- Pairwise distinct weights force a coordinate subspace, with its original rank. -/
theorem coordinate_limit [Fintype α] {w : α → ℕ} (hw : Function.Injective w)
    (E : Submodule F (α → F)) :
    ∃ s : Finset α, s.card = finrank F E ∧
      ∀ x, x ∈ p.limit w E ↔ ∀ i, i ∉ s → x i = 0 := by
  classical
  let l := ResidueField p.ring
  let L := p.limit w E
  let s := univ.filter (fun i => Pi.single i 1 ∈ L)
  have hmem (i : α) : i ∈ s ↔ Pi.single i 1 ∈ L := by simp [s]
  have hzero (x : α → l) (hx : x ∈ L) (i : α) (hi : i ∉ s) : x i = 0 := by
    by_contra hne
    apply hi
    apply (hmem _).mpr
    have h := p.limit_fixed onto w E (fun j => if j = w i then (x i)⁻¹ else 0) x hx
    convert h using 1
    funext j
    by_cases hji : j = i
    · simp [hji, hne]
    · simp [hji, hw.eq_iff]
  let v : s → α → l := fun i => Pi.single i.1 1
  let B := Submodule.span l (Set.range v)
  have hb : B ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact (hmem _).mp i.property
  have hs (x : α → l) (hx : ∀ i, i ∉ s → x i = 0) : x ∈ B := by
    have he : ∑ i, x i • (Pi.single i 1 : α → l) = x := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply B.sum_mem
    intro i _
    by_cases hi : i ∈ s
    · exact B.smul_mem _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · rw [hx i hi, zero_smul]; exact B.zero_mem
  refine ⟨s, ?_, fun x => ⟨hzero x, fun h => hb (hs x h)⟩⟩
  have he : B = L := le_antisymm hb (fun x hx => hs x (hzero x hx))
  have li : LinearIndependent l v :=
    (Pi.linearIndependent_single_one α l).comp _ Subtype.val_injective
  rw [← p.finrank_limit w E]
  change s.card = finrank l L
  rw [← he, show B = Submodule.span l (Set.range v) from rfl,
    finrank_span_eq_card li, Fintype.card_coe]

end SlowParameter
end PermR90P5Border.Bridge

