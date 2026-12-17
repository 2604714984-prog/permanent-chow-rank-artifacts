module

public import PermExit1P2.CrossTrees
public import PermExit1P2.Powers

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

abbrev Edge (n : ℕ) := Word n 2

def col (V : Space K n 2) (A : Edge n) : Module.Dual K V :=
  (LinearMap.proj A).comp V.subtype

def rank (V : Space K n 2) (S : Finset (Edge n)) :=
  dim (span K (col V '' (↑S : Set (Edge n))))

theorem rankMono (V : Space K n 2) {S T : Finset (Edge n)} (h : S ⊆ T) :
    rank V S ≤ rank V T := dim_mono (span_mono (Set.image_mono h))

theorem rankJoin (V : Space K n 2) (S T : Finset (Edge n)) :
    rank V (S ∪ T) ≤ rank V S + rank V T := by
  unfold rank dim
  rw [coe_union,Set.image_union,Submodule.span_union]
  exact_mod_cast Nat.le.intro (Submodule.finrank_sup_add_finrank_inf_eq _ _)

theorem rankSize (V : Space K n 2) (S : Finset (Edge n)) :
    rank V S ≤ S.card := by
  unfold rank dim
  rw [Set.image_eq_range]
  exact_mod_cast (finrank_range_le_card (R:=K) (fun A : S => col V A)).trans_eq
    (Fintype.card_coe _)

def view (K : Type u) [Field K] (S : Finset (Edge n)) : Layer K n 2 →ₗ[K] (S → K) where
  toFun f A := f A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inside (U : Flags n) := univ.filter (fun A : Edge n => A.val ⊆ U)

def meets (U S : Flags n) := (inside U).filter (fun A => ∃ i ∈ A.val, i ∈ S)

def clean (V : Space K n 2) (R : Flags n) :=
  V ⊓ LinearMap.ker (view K (meets univ R))

def restrictMap (K : Type u) [Field K] (U : Flags n) : Layer K n 2 →ₗ[K] Layer K n 2 where
  toFun f A := if A.val ⊆ U then f A else 0
  map_add' f g := by funext A;split <;> simp_all
  map_smul' a f := by funext A;split <;> simp_all

def retain (V : Space K n 2) (U : Flags n) := V.map (restrictMap K U)

theorem rankProject (V : Space K n 2) (U : Flags n) (S : Finset (Edge n))
    (h : S ⊆ inside U) : rank V S ≤ rank (retain V U) S := by
  let f : V →ₗ[K] retain V U := (restrictMap K U).submoduleMap V
  let W := span K (col (retain V U) '' (↑S : Set (Edge n)))
  have le : span K (col V '' (↑S : Set (Edge n))) ≤ W.map f.dualMap := by
    refine span_le.mpr ?_
    rintro _ ⟨A,ha,rfl⟩
    refine ⟨col (retain V U) A,subset_span ⟨A,ha,rfl⟩,?_⟩
    apply LinearMap.ext
    intro x
    change (if A.val ⊆ U then x.val A else 0) = x.val A
    exact ite_eq_left (mem_filter.mp (h ha)).2
  exact (dim_mono le).trans (by unfold rank dim;exact_mod_cast Submodule.finrank_map_le _ _)

theorem rankRestrict {W V : Space K n 2} (h : W ≤ V) (S : Finset (Edge n)) :
    rank V S ≤ rank W S + (dim V-dim W) := by
  let f := Submodule.inclusion h
  let E := span K (col V '' (↑S : Set (Edge n)))
  have surj : Function.Surjective f.dualMap := by
    exact LinearMap.dualMap_surjective_of_injective (Submodule.inclusion_injective h)
  have k := f.dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Subspace.dual_finrank_eq,
    Subspace.dual_finrank_eq] at k
  have ke : dim W+dim (LinearMap.ker f.dualMap) = dim V := by unfold dim;exact_mod_cast k
  have g : E.map f.dualMap = span K (col W '' (↑S : Set (Edge n))) := by
    unfold E
    rw [Submodule.map_span,Set.image_image]
    rfl
  have u := rankOfMap f.dualMap E
  rw [g] at u
  change dim E ≤ _ + _
  unfold rank
  linarith only [u,ke,dim_mono (inf_le_right : E ⊓ LinearMap.ker f.dualMap ≤ _)]

