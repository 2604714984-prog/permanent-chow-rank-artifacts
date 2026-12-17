module

public import PermR90P5Border.GraphOrder
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! Restrictions of the unsaturated graph-coordinate algebra. A divided
difference on two actual points induces a functional on its cotangent space. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Order
open IsLocalRing

variable {R : Type*} [CommRing R] {ι ι' α : Type*} (X : α → ι → R)

section Restrict
variable (Y : α → ι' → R) (f : ι' → ι) (he : ∀ a i, Y a i = X a (f i))

include he in
theorem reindex_mem (x : generated X) : (fun i => atPoint X (f i) x) ∈ generated Y := by
  apply gen_induction X (p := fun x => (fun i => atPoint X (f i) x) ∈ generated Y) _ _ _ _ x
  · intro a
    simp only [at_gen, ← he]
    exact (gen Y a).property
  · intro r
    exact (generated Y).algebraMap_mem r
  · intro x y hx hy
    simp only [map_add]
    exact (generated Y).add_mem hx hy
  · intro x y hx hy
    simp only [map_mul]
    exact (generated Y).mul_mem hx hy

def reindex : generated X →+* generated Y where
  toFun x := ⟨fun i => atPoint X (f i) x, reindex_mem X Y f he x⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem reindex_gen (a : α) : reindex X Y f he (gen X a) = gen Y a :=
  Subtype.ext (funext (fun i => (he a i).symm))

theorem reindex_ground (r : R) :
    reindex X Y f he (algebraMap R _ r) = algebraMap R _ r := rfl

theorem reindex_surj : Function.Surjective (reindex X Y f he) := by
  apply gen_induction Y (p := fun y => ∃ x, reindex X Y f he x = y)
  · exact fun a => ⟨_, reindex_gen X Y f he a⟩
  · exact fun r => ⟨_, reindex_ground X Y f he r⟩
  · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,map_add _ u v⟩
  · rintro x y ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,map_mul _ u v⟩
end Restrict

variable [IsLocalRing R]

theorem descend {S : Type*} [CommRing S] (g : generated X →+* S)
    (h : ∀ r ∈ maximalIdeal R, g (algebraMap R _ r) = 0) :
    ∃ q : Fiber X →+* S, ∀ x, q (red X x) = g x := by
  have hle : fiberIdeal X ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.mpr
    (fun r hr => RingHom.mem_ker.mpr (h r hr))
  exact ⟨Ideal.Quotient.lift (fiberIdeal X) g (fun x hx => RingHom.mem_ker.mp (hle hx)),
    fun _ => rfl⟩

/-- Restriction to any subbatch acts on the unsaturated orders, and remains
surjective on the closed fiber. -/
theorem subbatch (Y : α → ι' → R) (f : ι' → ι) (he : ∀ a i, Y a i = X a (f i)) :
    ∃ q : Fiber X →+* Fiber Y, Function.Surjective q ∧
      (∀ a, q (red X (gen X a)) = red Y (gen Y a)) ∧ Ideal.map q (rad X) = rad Y := by
  obtain ⟨q,hq⟩ := descend X ((red Y).comp (reindex X Y f he)) (by
    intro r hr
    rw [RingHom.comp_apply, reindex_ground, red_ground, (residue_eq_zero_iff _).mpr hr, map_zero])
  have hg (a) : q (red X (gen X a)) = red Y (gen Y a) := by
    rw [hq,RingHom.comp_apply,reindex_gen]
  refine ⟨q, ?_, hg, ?_⟩
  · intro y
    obtain ⟨b,rfl⟩ := red_surjective Y y
    obtain ⟨a,rfl⟩ := reindex_surj X Y f he b
    exact ⟨_,hq a⟩
  · rw [rad,rad,Ideal.map_span,← Set.range_comp]
    simp only [Function.comp_def,hg]

section Tangent
variable (i j : ι) (d : R) (D : α → R)

omit [IsLocalRing R] in
theorem divisible_at (hf : ∀ a, X a i - X a j = d * D a) (x : generated X) :
    ∃ y, atPoint X i x - atPoint X j x = d * y := by
  apply gen_induction X (p := fun x => ∃ y, atPoint X i x - atPoint X j x = d * y) _ _ _ _ x
  · exact fun a => ⟨_,hf a⟩
  · exact fun r => ⟨0, by rw [at_ground,at_ground,sub_self,mul_zero]⟩
  · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v, ?_⟩
    rw [map_add,map_add,mul_add,← hu,← hv]
    ring
  · rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨atPoint X i x * v + u * atPoint X j y, ?_⟩
    rw [map_mul,map_mul,mul_add,mul_left_comm d _ v,← mul_assoc d u _,← hu,← hv]
    ring

theorem coincident (hv : ∀ a t, residue R (X a t) = 0) (x : generated X) :
    residue R (atPoint X i x) = residue R (atPoint X j x) := by
  apply gen_induction X (p := fun x =>
    residue R (atPoint X i x) = residue R (atPoint X j x)) _ _ _ _ x
  · intro a
    rw [at_gen,at_gen,hv,hv]
  · intro r
    rw [at_ground,at_ground]
  · intro x y hx hy
    simp only [map_add,hx,hy]
  · intro x y hx hy
    simp only [map_mul,hx,hy]

abbrev Jet (R : Type*) [CommRing R] [IsLocalRing R] :=
  TrivSqZeroExt (ResidueField R) (ResidueField R)

variable [IsDomain R]

theorem jet (hd : d ≠ 0) (hv : ∀ a t, residue R (X a t) = 0)
    (hf : ∀ a, X a i - X a j = d * D a) :
    ∃ g : generated X →+* Jet R,
      (∀ a, g (gen X a) = TrivSqZeroExt.inr (residue R (D a))) ∧
      ∀ r, g (algebraMap R _ r) = TrivSqZeroExt.inl (residue R r) := by
  choose δ hδ using divisible_at X i j d D hf
  have test (x : generated X) (q : R) (h : atPoint X i x - atPoint X j x = d*q) :
      δ x = q := mul_left_cancel₀ hd ((hδ x).symm.trans h)
  have hground (r) : δ (algebraMap R _ r) = 0 :=
    test _ _ (by rw [at_ground,at_ground,sub_self,mul_zero])
  have hg (a) : δ (gen X a) = D a := test _ _ (hf a)
  let g : generated X →+* Jet R := {
    toFun x := ⟨residue R (atPoint X i x),residue R (δ x)⟩
    map_zero' := by
      have hz : δ 0 = 0 := test _ _ (by simp)
      apply TrivSqZeroExt.ext <;> simp [hz]
    map_one' := by
      have hz : δ 1 = 0 := test _ _ (by simp)
      apply TrivSqZeroExt.ext <;> simp [hz]
    map_add' x y := by
      have hsum : δ (x+y) = δ x + δ y := by
        apply test
        rw [map_add,map_add,mul_add,← hδ,← hδ]
        ring
      apply TrivSqZeroExt.ext <;> simp [hsum] <;> rfl
    map_mul' x y := by
      have hm : δ (x*y) = atPoint X i x * δ y + δ x * atPoint X j y := by
        apply test
        rw [map_mul,map_mul,mul_add,mul_left_comm d _ (δ y),← mul_assoc d (δ x) _,← hδ,← hδ]
        ring
      apply TrivSqZeroExt.ext
      · simp; rfl
      · change residue R (δ (x*y)) =
          residue R (atPoint X i x) * residue R (δ y) + residue R (δ x) * residue R (atPoint X i y)
        rw [hm,map_add,map_mul,map_mul,coincident X i j hv y] }
  refine ⟨g,?_,?_⟩
  · intro a
    change (⟨residue R (atPoint X i (gen X a)), residue R (δ (gen X a))⟩ : Jet R) = _
    rw [hg,at_gen,hv]
    rfl
  · intro r
    change (⟨residue R (atPoint X i (algebraMap R _ r)),
      residue R (δ (algebraMap R _ r))⟩ : Jet R) = _
    rw [hground,at_ground,map_zero]
    rfl

/-- A normalised two-point divided difference factors through the fiber and
annihilates the square of the radical. No grading on the order is assumed. -/
theorem tangent (hd : d ≠ 0) (hv : ∀ a t, residue R (X a t) = 0)
    (hf : ∀ a, X a i - X a j = d * D a) :
    ∃ l : Fiber X →ₗ[ResidueField R] ResidueField R,
      (∀ a, l (red X (gen X a)) = residue R (D a)) ∧
      ∀ u ∈ rad X ^ 2, l u = 0 := by
  obtain ⟨g,hg,hc⟩ := jet X i j d D hd hv hf
  obtain ⟨q,hq⟩ := descend X g (by
    intro r hr
    rw [hc,(residue_eq_zero_iff _).mpr hr]
    rfl)
  have hqg (a) : q (red X (gen X a)) = TrivSqZeroExt.inr (residue R (D a)) :=
    (hq _).trans (hg _)
  have hqc (r : ResidueField R) : q (algebraMap _ (Fiber X) r) = TrivSqZeroExt.inl r := by
    obtain ⟨r,rfl⟩ := residue_surjective r
    rw [← red_ground,hq,hc]
  let l : Fiber X →ₗ[ResidueField R] ResidueField R := {
    toFun x := (q x).snd
    map_add' x y := by rw [map_add]; rfl
    map_smul' r x := by
      rw [Algebra.smul_def,map_mul,hqc]
      change r * (q x).snd + 0 * (q x).fst = r * (q x).snd
      rw [zero_mul,add_zero] }
  refine ⟨l,fun a => ?_,?_⟩
  · change (q _).snd = _
    rw [hqg]
    rfl
  let π : Fiber X →+* ResidueField R := {
    toFun x := (q x).fst
    map_zero' := by rw [map_zero]; rfl
    map_one' := by rw [map_one]; rfl
    map_add' x y := by rw [map_add]; rfl
    map_mul' x y := by rw [map_mul]; rfl }

  have hrad : rad X ≤ RingHom.ker π := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    apply RingHom.mem_ker.mpr
    change (q _).fst = _
    rw [hqg]
    rfl
  have hsq : rad X ^ 2 ≤ RingHom.ker q := by
    rw [pow_two,Ideal.mul_le]
    intro x hx y hy
    have hx' : (q x).fst = 0 := RingHom.mem_ker.mp (hrad hx)
    have hy' : (q y).fst = 0 := RingHom.mem_ker.mp (hrad hy)
    apply RingHom.mem_ker.mpr
    rw [map_mul]
    apply TrivSqZeroExt.ext
    · change (q x).fst * (q y).fst = 0
      rw [hx',zero_mul]
    · change (q x).fst * (q y).snd + (q x).snd * (q y).fst = 0
      rw [hx',hy',zero_mul,mul_zero,add_zero]
  intro u hu
  change (q u).snd = 0
  rw [RingHom.mem_ker.mp (hsq hu)]
  rfl

end Tangent
end PermR90P5Border.Bridge.Order
