module
public import PermAllN.Wave93B.EvenSuffix
public import PermAllN.Wave93.CommonPencil

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Clifford
set_option maxHeartbeats 1600000

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

abbrev EndSpace (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  Submodule K (Module.End K V)

def sz (U : Submodule K V) : ℚ := finrank K U
def im (U : Submodule K V) (x : Module.End K V) := sz (U.map x)
def held (U : Submodule K V) (x : Module.End K V) := U ⊓ ker x
def Best (X : EndSpace K V) (U : Submodule K V) (x : Module.End K V) :=
  ∀ a ∈ X, im U a ≤ im U x

theorem sz_mono {U W : Submodule K V} (h : U ≤ W) : sz U ≤ sz W := by
  unfold sz
  exact_mod_cast Submodule.finrank_mono h

theorem null (U : Submodule K V) (x : Module.End K V) :
    im U x + sz (held U x) = sz U := by
  have e := restrict_rank x U
  rw [rk,range_domRestrict] at e
  unfold im sz held
  exact_mod_cast e

omit [FiniteDimensional K V] in
theorem im_mul (U : Submodule K V) (x y : Module.End K V) :
    im U (x*y) = im (U.map y) x := by
  unfold im
  have e : U.map (x*y) = (U.map y).map x := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,⟨b,hb,rfl⟩,rfl⟩
    rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b,hb,rfl⟩
  rw [e]

theorem select_op [Infinite K] (X : EndSpace K V) (D : Finset (Submodule K V)) :
    ∃ x ∈ X, ∀ U ∈ D, Best X U x := by
  let T (U : Submodule K V) : X →ₗ[K] U →ₗ[K] V :=
    { toFun := fun x => x.val.domRestrict U
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  obtain ⟨x,hx⟩ := simultaneous (P:=↥X) T D
  refine ⟨x,x.property,?_⟩
  intro U hU a ha
  have he := hx U hU ⟨a,ha⟩
  change rk (a.domRestrict U) ≤ rk (x.val.domRestrict U) at he
  rw [rk,rk,range_domRestrict,range_domRestrict] at he
  unfold im sz
  exact_mod_cast he

structure Axes (K V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  X : EndSpace K V
  Y : EndSpace K V
  row : ∀ x ∈ X, x*x=0
  col : ∀ y ∈ Y, y*y=0
  comm : ∀ x ∈ X, ∀ y ∈ Y, x*y=y*x

theorem exists_peak (D : Axes K V) (U : Submodule K V) :
    ∃ a : ℕ, (∃ x ∈ D.X, ∃ y ∈ D.Y, finrank K (U.map (x*y))=a) ∧
      ∀ x ∈ D.X, ∀ y ∈ D.Y, finrank K (U.map (x*y))≤a := by
  classical
  let s := (Finset.range (finrank K V+1)).filter fun a =>
    ∃ x ∈ D.X, ∃ y ∈ D.Y, finrank K (U.map (x*y))=a
  have hs (x) (hx : x ∈ D.X) (y) (hy : y ∈ D.Y) : finrank K (U.map (x*y)) ∈ s :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le _)),x,hx,y,hy,rfl⟩
  obtain ⟨a,ha,he⟩ := exists_max_image s id ⟨_,hs _ (Submodule.zero_mem _) _ (Submodule.zero_mem _)⟩
  exact ⟨a,(mem_filter.mp ha).2,fun x hx y hy => he _ (hs x hx y hy)⟩

def peakK (D : Axes K V) (U : Submodule K V) : ℚ := (exists_peak D U).choose
theorem peak_attained (D : Axes K V) (U : Submodule K V) :
    ∃ x ∈ D.X, ∃ y ∈ D.Y, im U (x*y)=peakK D U := by
  obtain ⟨x,hx,y,hy,e⟩ := (exists_peak D U).choose_spec.1
  exact ⟨x,hx,y,hy,congrArg (Nat.cast : ℕ → ℚ) e⟩

theorem peak_ge {D : Axes K V} {x y} (hx : x ∈ D.X) (hy : y ∈ D.Y)
    (U : Submodule K V) : im U (x*y) ≤ peakK D U := by
  unfold im sz peakK
  exact_mod_cast (exists_peak D U).choose_spec.2 x hx y hy

def Proportion (S : EndSpace K V) (U : Submodule K V) (n j : ℕ) : Prop :=
  ∀ x, Best S U x → n * sz (held U x) ≤ j * sz U

structure Layers (D : Axes K V) (U : ℕ → Submodule K V) (n : ℕ) : Prop where
  extendsTo : ∀ j<n, ∀ x ∈ D.X, ∀ y ∈ D.Y, (U j).map (x*y) ≤ U (j+1)
  alongX : ∀ j≤n, ∀ W ≤ U j, Proportion D.X W n j
  alongY : ∀ j≤n, ∀ W ≤ U j, Proportion D.Y W n j
  across : ∀ j<n, ∀ x ∈ D.X, Proportion D.Y ((U j).map x) n j

end Clifford

end PermAllN.Wave93B
