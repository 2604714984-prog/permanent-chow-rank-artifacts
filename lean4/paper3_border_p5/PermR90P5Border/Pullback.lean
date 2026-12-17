module

public import PermR90P5Border.GraphOrder

/-! Pulling a family of subspaces back through the unsaturated order. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Order
open Module IsLocalRing Finset LinearMap
variable {F ι α β : Type*} [Field F] (O : ValuationSubring F)
  [Fintype ι] [Finite α] (X : α → ι → O) (s : Separated X)

def ev (i : ι) := O.subtype.comp (atPoint X i)

def changeBasis (s : Separated X) : (ι → F) →ₗ[F] (ι → F) where
  toFun v i := ∑ j, v j * ev O X i (integralBasis X s j)
  map_add' v w := by ext; simp [add_mul,sum_add_distrib]
  map_smul' c v := by ext; simp [mul_assoc,mul_sum]

theorem changeBasis_sum (x : generated X) (i : ι) :
    changeBasis O X s (fun j => ((integralBasis X s).repr x j : F)) i = ev O X i x := by
  have he := congrArg (ev O X i) ((integralBasis X s).sum_repr x)
  simp only [map_sum, Algebra.smul_def, map_mul] at he
  exact he

theorem changeBasis_onto : Function.Surjective (changeBasis O X s) := by
  classical
  have hm (i : ι) : (Pi.single i 1 : ι → F) ∈ range (changeBasis O X s) := by
    obtain ⟨z,hz,ho⟩ := indicator X s i
    have hn : ev O X i z ≠ 0 := fun h => hz (O.subtype_injective (h.trans (map_zero _).symm))
    have hh : (fun j => ev O X j z) ∈ range (changeBasis O X s) :=
      ⟨_,funext (changeBasis_sum O X s z)⟩
    rw [← Submodule.smul_mem_iff _ hn]
    convert hh using 1
    funext j
    by_cases hj : j = i
    · simp [hj]
    · simp [ev,ho j hj,hj]
  intro v
  change v ∈ range (changeBasis O X s)
  have he : v = ∑ i, v i • (Pi.single i 1 : ι → F) := by
    ext; simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)

def transform (s : Separated X) : (β × ι → F) →ₗ[F] (ι → β → F) where
  toFun w i b := changeBasis O X s (fun j => w (b,j)) i
  map_add' v w := by funext i b; simp [changeBasis, add_mul,sum_add_distrib]
  map_smul' a v := by funext i b; simp [changeBasis,mul_assoc,mul_sum]

theorem transform_onto : Function.Surjective (transform (β := β) O X s) := by
  intro v
  choose w hw using fun b => changeBasis_onto O X s (fun i => v i b)
  exact ⟨fun p => w p.1 p.2,funext fun i => funext fun b => congrFun (hw b) i⟩

theorem map_dimension {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (f : V →ₗ[k] W) (E : Submodule k V)
    (hf : Function.Injective f) : finrank k (E.map f) = finrank k E := by
  have h : range (f.domRestrict E) = E.map f := by
    rw [domRestrict, range_comp, Submodule.range_subtype]
  rw [← h]
  exact finrank_range_of_inj (hf.comp (Submodule.subtype_injective E))

def decode (s : Separated X) :
    (β × ι → ResidueField O) →ₗ[ResidueField O] (β → Fiber X) where
  toFun w b := (fiberBasis X s).equivFun.symm (fun j => w (b,j))
  map_add' _ _ := by funext b; exact map_add (fiberBasis X s).equivFun.symm _ _
  map_smul' _ _ := by funext b; exact map_smul (fiberBasis X s).equivFun.symm _ _

theorem decode_injective : Function.Injective (decode (β := β) O X s) := by
  intro v w he
  funext ⟨b,i⟩
  exact congrFun ((fiberBasis X s).equivFun.symm.injective
    (show (fiberBasis X s).equivFun.symm (fun j => v (b,j)) =
      (fiberBasis X s).equivFun.symm (fun j => w (b,j)) from congrFun he b)) i

variable (E : ι → Submodule F (β → F))

def pull (s : Separated X) (E : ι → Submodule F (β → F)) :=
  (special O (residue O) residue_surjective
    ((Submodule.pi Set.univ E).comap (transform O X s))).map (decode O X s)

def tupleEquiv : (↥(Submodule.pi Set.univ E)) ≃ₗ[F] (∀ i, E i) where
  toFun x i := ⟨x.val i, x.property i (Set.mem_univ _)⟩
  invFun x := ⟨fun i => (x i).val, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_dim [Fintype β] :
    finrank (ResidueField O) (pull O X s E) = ∑ i, finrank F (E i) := by
  have dim : finrank F (β × ι → F) = finrank F (ι → β → F) := by
    rw [finrank_pi,Fintype.card_prod,Module.finrank_pi_fintype]
    simp [mul_comm]
  have hs := transform_onto (β := β) O X s
  have hin := (injective_iff_surjective_of_finrank_eq_finrank dim).mpr hs
  rw [pull, map_dimension _ _ (decode_injective O X s), finrank_special,
    ← map_dimension _ _ hin, Submodule.map_comap_eq, range_eq_top.mpr hs, top_inf_eq,
    (tupleEquiv E).finrank_eq, Module.finrank_pi_fintype]

theorem pull_lift {v : β → Fiber X} (hv : v ∈ pull O X s E) :
    ∃ u : β → generated X, (∀ i, (fun b => ev O X i (u b)) ∈ E i) ∧
      ∀ b, red X (u b) = v b := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hv
  let u := fun b => ∑ j, w (b,j) • integralBasis X s j
  refine ⟨u,fun i => ?_, fun b => ?_⟩
  · have hi := hw i (Set.mem_univ _)
    change (fun b => ∑ j, (w (b,j) : F) * ev O X i (integralBasis X s j)) ∈ E i at hi
    simp only [u,map_sum,Algebra.smul_def,map_mul]
    exact hi
  · change _ = (fiberBasis X s).equivFun.symm (fun j => residue O (w (b,j)))
    simp only [u,map_sum,Algebra.smul_def,map_mul,red_ground,Basis.equivFun_symm_apply,
      fiberBasis_apply]

theorem pull_mem (u : β → generated X)
    (hu : ∀ i, (fun b => ev O X i (u b)) ∈ E i) :
    (fun b => red X (u b)) ∈ pull O X s E := by
  let w : β × ι → O := fun p => (integralBasis X s).repr (u p.1) p.2
  refine ⟨_,⟨w,?_,rfl⟩,?_⟩
  · intro i _
    change (fun b => changeBasis O X s (fun j => ((integralBasis X s).repr (u b) j : F)) i) ∈ E i
    simp only [changeBasis_sum,hu]
  · funext b
    change (fiberBasis X s).equivFun.symm (fun j => residue O (w (b,j))) = _
    rw [Basis.equivFun_symm_apply]
    have he := congrArg (red X) ((integralBasis X s).sum_repr (u b))
    simp only [Algebra.smul_def, fiberBasis_apply]
    simp only [map_sum, Algebra.smul_def, map_mul,red_ground] at he
    exact he

theorem pull_smul (a : Fiber X) {v : β → Fiber X} (hv : v ∈ pull O X s E) :
    a • v ∈ pull O X s E := by
  obtain ⟨u,hu,he⟩ := pull_lift O X s E hv
  obtain ⟨c,rfl⟩ := red_surjective X a
  have hm := pull_mem O X s E (fun b => c * u b) (by
    intro i
    simp only [map_mul]
    exact (E i).smul_mem (ev O X i c) (hu i))
  simp only [map_mul,he] at hm
  exact hm

end PermR90P5Border.Bridge.Order

