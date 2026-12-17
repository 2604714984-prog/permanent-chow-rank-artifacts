module

public import PermR90P5Border.OrderRestriction

/-! The common point and its nilpotent augmentation ideal. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Order
open IsLocalRing Finset Module
variable {R : Type*} [CommRing R] [IsLocalRing R] {ι α : Type*} (X : α → ι → R)

theorem augmentation (hv : ∀ a i, residue R (X a i) = 0) (i : ι) :
    ∃ f : Dual (ResidueField R) (Fiber X), f 1 = 1 ∧
      (∀ u, u ∈ rad X ↔ f u = 0) ∧
      (∀ u, u - f u • (1 : Fiber X) ∈ rad X) := by
  obtain ⟨q,hq⟩ := descend X ((residue R).comp (atPoint X i)) (by
    intro r hr
    exact (residue_eq_zero_iff r).mpr hr)
  have eq (r : ResidueField R) : q (algebraMap _ _ r) = r := by
    obtain ⟨r,rfl⟩ := residue_surjective r
    rw [← red_ground,hq]
    rfl
  let f : Dual (ResidueField R) (Fiber X) :=
    { toFun := q
      map_add' := map_add q
      map_smul' := fun c x => by rw [Algebra.smul_def,map_mul,eq]; rfl }
  have hk : rad X ≤ RingHom.ker q := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    change q (red X (gen X a)) = 0
    rw [hq]
    exact hv a i
  have ht (x : Fiber X) : x - algebraMap _ _ (q x) ∈ rad X := by
    obtain ⟨x,rfl⟩ := red_surjective X x
    apply gen_induction X (p := fun z => red X z - algebraMap _ _ (q (red X z)) ∈ rad X)
      _ _ _ _ x
    · intro a
      have hz : q (red X (gen X a)) = 0 := (hq _).trans (hv a i)
      rw [hz,map_zero,sub_zero]
      exact Ideal.subset_span ⟨a,rfl⟩
    · intro r
      rw [red_ground,eq,sub_self]
      exact zero_mem _
    · intro y z hy hz
      rw [map_add,map_add,map_add,add_sub_add_comm]
      exact add_mem hy hz
    · intro y z hy hz
      rw [map_mul,map_mul,map_mul]
      let g := algebraMap (ResidueField R) (Fiber X)
      have h := add_mem (Ideal.mul_mem_left (rad X) (red X y) hz)
        (Ideal.mul_mem_right (g (q (red X z))) (rad X) hy)
      convert h using 1
      unfold g
      ring
  refine ⟨f,map_one q,fun u => ⟨fun hu => hk hu,fun hu => ?_⟩,fun u => ?_⟩
  · change q u = 0 at hu
    simpa [hu] using ht u
  · rw [Algebra.smul_def, mul_one]
    exact ht u

theorem radical_nil [Fintype ι] (hv : ∀ a i, residue R (X a i) = 0)
    (x : Fiber X) (hx : x ∈ rad X) : x ^ Fintype.card ι = 0 := by
  obtain ⟨y,rfl⟩ := red_surjective X x
  have he (i : ι) : residue R (atPoint X i y) = 0 := by
    obtain ⟨q,hq⟩ := descend X ((residue R).comp (atPoint X i))
      (fun r hr => (residue_eq_zero_iff r).mpr hr)
    have hk : rad X ≤ RingHom.ker q := by
      apply Ideal.span_le.mpr
      rintro _ ⟨a,rfl⟩
      change q (red X (gen X a)) = 0
      rw [hq]
      exact hv a i
    exact (hq y).symm.trans (RingHom.mem_ker.mp (hk hx))
  have hp : ∏ i, (y - algebraMap R _ (atPoint X i y)) = 0 := by
    apply Subtype.ext
    funext j
    change atPoint X j _ = 0
    rw [map_prod]
    exact prod_eq_zero (mem_univ j) (by rw [map_sub,at_ground,sub_self])
  simpa [map_prod,red_ground,he] using congrArg (red X) hp

end PermR90P5Border.Bridge.Order

