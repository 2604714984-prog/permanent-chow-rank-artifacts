module

public import PermExit1P2.RootLog

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

structure Labels (R : Flags n) (m : ℕ) where
  f : Fin m ↪ Fin n
  onto : univ.map f = Rᶜ

namespace Labels
variable (e : Labels R m)

theorem make (R : Flags n) : Nonempty (Labels R (n-R.card)) := by
  let p := (Fintype.equivFinOfCardEq (show Fintype.card ↥(Rᶜ) = n-R.card by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin])).symm
  let f := p.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨⟨f,?_⟩⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_map.mp h
    exact (p j).property
  intro h
  obtain ⟨j,hj⟩ := p.surjective ⟨i,h⟩
  exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

theorem fresh (i : Fin m) : e.f i ∉ R :=
  mem_compl.mp (e.onto ▸ (mem_map.mpr ⟨i,mem_univ _,rfl⟩ : e.f i ∈ univ.map e.f))

theorem subset (S : Flags m) : S.map e.f ⊆ Rᶜ := by
  rw [← e.onto]
  exact map_subset_map.mpr (subset_univ _)

theorem fromFree (S : Flags n) (h : S ⊆ Rᶜ) : ∃ T : Flags m, T.map e.f = S := by
  refine ⟨univ.filter (fun i => e.f i ∈ S),?_⟩
  ext i
  constructor
  · intro l
    obtain ⟨j,hj,rfl⟩ := mem_map.mp l
    exact (mem_filter.mp hj).2
  intro l
  have t := h l
  rw [← e.onto] at t
  obtain ⟨j,hj,rfl⟩ := mem_map.mp t
  exact mem_map.mpr ⟨j,mem_filter.mpr ⟨hj,l⟩,rfl⟩

theorem disj (p : P ⊆ R) (T : Flags m) : Disjoint P (T.map e.f) :=
  disjoint_left.mpr fun _ a b => mem_compl.mp (e.subset _ b) (p a)

def extend (p : P ⊆ R) (hs : P.card+d=s) (T : Word m d) : Word n s :=
  ⟨P ∪ T.val.map e.f,by rw [card_union_of_disjoint (e.disj p _),card_map,T.property,hs]⟩

def read (K : Type u) [Field K] (p : P ⊆ R) (hs : P.card+d=s) :
    Layer K n s →ₗ[K] Layer K m d where
  toFun x T := x (e.extend p hs T)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem covers (p : P ⊆ R) (hs : P.card+d=s) (A : Word n s) (ha : A.val ∩ R=P) :
    ∃ T, e.extend p hs T = A := by
  obtain ⟨T,hT⟩ := e.fromFree (A.val \ R) (fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2)
  have eq : P ∪ T.map e.f = A.val := by rw [hT,← ha];ext i;simp
  have g := congrArg Finset.card eq
  rw [card_union_of_disjoint (e.disj p _),card_map,A.property] at g
  exact ⟨⟨T,by omega⟩,Subtype.ext eq⟩

theorem dimRead {V : Space K n s} (p : P ⊆ R) (hs : P.card+d=s) (h : Supported R P V) :
    dim (V.map (e.read K p hs)) = dim V := by
  have z : V ⊓ LinearMap.ker (e.read K p hs) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    funext A
    change x A = 0
    by_contra nz
    obtain ⟨T,rfl⟩ := e.covers p hs A (h x hx.1 A nz)
    exact nz (congrFun (LinearMap.mem_ker.mp hx.2) T)
  have g := rankOfMap (e.read K p hs) V
  rw [z,show dim (⊥ : Space K n s) = 0 by simp [dim],add_zero] at g
  exact g

theorem markRead (p : P ⊆ R) (hs : P.card+d=s) (x : Layer K n s) (i : Fin m) :
    wordProject K d i (e.read K p hs x) = e.read K p hs (wordProject K s (e.f i) x) := by
  funext A
  have u : e.f i ∉ P := fun h => e.fresh i (p h)
  simp [wordProject,read,extend,u]

theorem piecesRead {V : Space K n s} (p : P ⊆ R) (hs : P.card+d=s) (h : Supported R P V)
    (i : Fin m) (a : Bool) :
    dim (piece (V.map (e.read K p hs)) i a) = dim (piece V (e.f i) a) := by
  have z : dim (piece (V.map (e.read K p hs)) i true) = dim (piece V (e.f i) true) := by
    have g : Supported R P (piece V (e.f i) true) := by
      rintro _ ⟨y,hy,rfl⟩ A hz
      exact h y hy A (fun z => hz (by simp [wordProject,z]))
    rw [← e.dimRead p hs g]
    unfold piece
    simp only [ite_true]
    apply congrArg dim
    apply le_antisymm
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(e.markRead p hs x i).symm⟩
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,e.markRead p hs x i⟩
  cases a
  · linarith only [pieceSplit V (e.f i),pieceSplit (V.map (e.read K p hs)) i,e.dimRead p hs h,z]
  exact z
