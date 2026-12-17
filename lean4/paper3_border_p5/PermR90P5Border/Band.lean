module

public import PermR90P5Border.MixedRank
public import PermR90P5Border.Pullback

/-! Dimension and equality for a matrix subspace over a finite algebra. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Band
open Module LinearMap Mixed
variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [FiniteDimensional k A]

def read (f : Dual k A) : Q A →ₗ[k] Q k where
  toFun v i j := f (v i j)
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

def over (S : Submodule k (Q k)) (A : Type*) [CommRing A] [Algebra k A] :
    Submodule k (Q A) where
  carrier := {h | ∀ f : Dual k A, read f h ∈ S}
  zero_mem' f := by rw [map_zero]; exact zero_mem _
  add_mem' hv hw f := by rw [map_add]; exact S.add_mem (hv f) (hw f)
  smul_mem' c _ hv f := by rw [map_smul]; exact S.smul_mem _ (hv f)

def embed (A : Type*) [CommRing A] [Algebra k A] (S : Submodule k (Q k)) :
    over S A →ₗ[k] (Dual k A →ₗ[k] S) where
  toFun h := {
    toFun f := ⟨read f h.val,h.property f⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  map_add' h h' := by ext; simp [read]
  map_smul' c h := by ext; simp [read]

theorem embed_inj (S : Submodule k (Q k)) : Function.Injective (embed A S) := by
  intro x y he
  apply Subtype.ext
  funext i j
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  rw [map_sub,sub_eq_zero]
  exact congrFun (congrFun (congrArg Subtype.val (DFunLike.congr_fun he f)) i) j

theorem over_le (S : Submodule k (Q k)) :
    finrank k (over S A) ≤ finrank k A * finrank k S := by
  have h := LinearMap.finrank_le_finrank_of_injective (embed_inj (A := A) S)
  rwa [Module.finrank_linearMap, Subspace.dual_finrank_eq] at h

def tensor (v : Q k) (u : A) : Q A := fun i j => v i j • u

omit [FiniteDimensional k A] in
theorem read_tensor (f : Dual k A) (v : Q k) (u : A) :
    read f (tensor v u) = f u • v := by
  ext i j
  exact (map_smul f (v i j) u).trans (mul_comm _ _)

omit [FiniteDimensional k A] in
theorem tensor_mem {S : Submodule k (Q k)} {v : Q k} (hv : v ∈ S) (u : A) :
    tensor v u ∈ over S A := by
  intro f
  rw [read_tensor]
  exact S.smul_mem _ hv

theorem dim_kernel (S : Submodule k (Q k)) (f : Dual k A) (hf : f 1 = 1) :
    finrank k ↥(over S A ⊓ ker (read f)) + finrank k S ≤ finrank k A * finrank k S := by
  have h : S ≤ range ((read f).domRestrict (over S A)) := by
    intro v hv
    exact ⟨⟨_, tensor_mem hv (1 : A)⟩, (read_tensor f v _).trans (by rw [hf,one_smul])⟩
  have hh := restricted_rank (read f) (over S A)
  exact (Nat.add_le_add_left (Submodule.finrank_mono h) _).trans
    (((Nat.add_comm _ _).trans hh).le.trans (over_le S))

def constants (C : Submodule k (Q A)) (f : Dual k A) := C.map (read f)

omit [FiniteDimensional k A] in
theorem const_le {C : Submodule k (Q A)} {S : Submodule k (Q k)}
    (h : C ≤ over S A) (f : Dual k A) : constants C f ≤ S := by
  rintro _ ⟨v,hv,rfl⟩
  exact h hv f

theorem count {C : Submodule k (Q A)} {S : Submodule k (Q k)}
    (h : C ≤ over S A) {f : Dual k A} (hf : f 1 = 1) :
    finrank k C + finrank k S ≤ finrank k (constants C f) + finrank k A * finrank k S := by
  have h1 := restricted_rank (read f) C
  rw [domRestrict, range_comp, Submodule.range_subtype] at h1
  have h2 := Submodule.finrank_mono (inf_le_inf h (le_refl (ker (read f))))
  have h3 := dim_kernel S f hf
  unfold constants
  omega

theorem full_kernel {C : Submodule k (Q A)} {S : Submodule k (Q k)}
    (h : C ≤ over S A) {f : Dual k A} (hf : f 1 = 1)
    (he : finrank k (constants C f) + finrank k A * finrank k S ≤ finrank k C + finrank k S)
    {u : A} (hu : f u = 0) {v : Q k} (hv : v ∈ S) :
    tensor v u ∈ C := by
  have h1 := restricted_rank (read f) C
  rw [domRestrict, range_comp, Submodule.range_subtype] at h1
  have h3 := dim_kernel S f hf
  unfold constants at he
  have hh : C ⊓ ker (read f) = over S A ⊓ ker (read f) :=
    Submodule.eq_of_le_of_finrank_le (inf_le_inf h le_rfl) (by omega)
  have hx : tensor v u ∈ over S A ⊓ ker (read f) :=
    ⟨tensor_mem hv _,mem_ker.mpr (by rw [read_tensor,hu,zero_smul])⟩
  rw [← hh] at hx
  exact hx.1

end PermR90P5Border.Bridge.Band

