module

public import PermExit1P2.Chart

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

namespace Labels
variable (e : Labels R m)

def linear (X : Space K n 1) := (Tall.clean X R).map
  (e.read K (empty_subset _) (by simp : (∅ : Flags n).card+1=1))

theorem lineSite (x : Layer K n 1) (i : Fin m) :
    site (e.read K (empty_subset _) (by simp : (∅ : Flags n).card+1=1) x) i = site x (e.f i) := by
  unfold site
  change x _ = x _
  congr 1

theorem readMul (p : P ⊆ R) (hs : P.card+d=s) (x : Layer K n 1) (h : Avoids x R)
    (y : Layer K n s) :
    e.read K p (by omega : P.card+(d+1)=s+1) (product x y) =
      product (e.read K (empty_subset _) (by simp : (∅ : Flags n).card+1=1) x) (e.read K p hs y) := by
  funext T
  let C := e.extend p (by omega : P.card+(d+1)=s+1) T
  change product x y C = _
  unfold product
  have eq : C.val = P ∪ T.val.map e.f := rfl
  let g := fun i => if hi : i ∈ C.val then site x i*y (strip C i hi) else 0
  change ∑ i ∈ C.val, g i = _
  have z : ∑ i ∈ P, g i = 0 := sum_eq_zero fun i hi => by simp [g,h i (p hi)]
  rw [eq,sum_union (e.disj p _),z,zero_add,sum_map]
  apply sum_congr rfl
  intro i hi
  have u : e.f i ∈ C.val := mem_union_right _ (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
  have t : strip C (e.f i) u = e.extend p hs (strip T i hi) := by
    apply Subtype.ext
    change (P ∪ T.val.map e.f).erase (e.f i) = P ∪ (T.val.erase i).map e.f
    have v : e.f i ∉ P := fun l => e.fresh i (p l)
    rw [map_erase]
    ext j
    by_cases a : j=e.f i
    · simp [a,v]
    simp [a]
  simp only [g,dite_eq_left u,dite_eq_left hi,t,e.lineSite]
  rfl

theorem ranks (X : Space K n 1) (S : Flags m) :
    dim (cols (Tall.clean X R) (S.map e.f)) ≤ dim (cols (e.linear X) S) := by
  let f : Tall.clean X R →ₗ[K] e.linear X :=
    (e.read K (empty_subset _) (by simp : (∅ : Flags n).card+1=1)).submoduleMap _
  have g : cols (Tall.clean X R) (S.map e.f) ≤ (cols (e.linear X) S).map f.dualMap := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,hj,rfl⟩ := mem_map.mp (show i ∈ S.map e.f from hi)
    exact ⟨column (e.linear X) j,subset_span ⟨j,hj,rfl⟩,LinearMap.ext fun x => e.lineSite x.val j⟩
  exact (dim_mono g).trans (by unfold dim;exact_mod_cast Submodule.finrank_map_le _ _)

theorem average (X : Space K n 1) (a : matchesRank L X) (k : ℕ) :
    avgDefect (e.linear X) k ≤ totalMean L R k := by
  have eq : Rᶜ.card = m := by rw [← e.onto,card_map,card_univ,Fintype.card_fin]
  unfold avgDefect totalMean fixedMean
  rw [eq,card_univ,Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let f := fun T : Flags m => nullity L (R ∪ T.map e.f)
  apply le_trans (b:=∑ T ∈ univ.powersetCard k, f T)
  · apply sum_le_sum
    intro T _
    have h := Tall.cutCols X R (T.map e.f)
    have z := nullityNonneg L R
    have d : Disjoint R (T.map e.f) := e.disj (Subset.refl R) T
    unfold f nullity
    unfold nullity at z
    rw [card_union_of_disjoint d,card_map,Nat.cast_add,a]
    rw [a] at z
    linarith only [z,h,e.ranks X T]
  apply le_of_eq
  apply sum_bij (fun T _ => T.map e.f)
  · intro T ht
    exact mem_powersetCard.mpr ⟨e.subset T,by rw [card_map];exact (mem_powersetCard.mp ht).2⟩
  · exact fun _ _ _ _ he => Finset.map_injective _ he
  · intro S hs
    obtain ⟨T,rfl⟩ := e.fromFree S (mem_powersetCard.mp hs).1
    exact ⟨T,mem_powersetCard.mpr ⟨subset_univ _,by rw [← card_map (f:=e.f)];exact (mem_powersetCard.mp hs).2⟩,rfl⟩
  exact fun _ _ => rfl

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {v : Cursor K n A.s}

def node (e : Labels v.R v.m) (h : v.hits.card ≤ A.s) (hs : CommonSlices A v)
    (J : P2BridgeInterface K v.m) (f : ∀ j, Tiny.coefficients I j) (g : ∀ j, Tiny.coefficients J j)
    (b : ℕ) : CommonNode J v.occupation b where
  X := e.linear A.X
  Y := fun j => (v.pieces j).map (e.read K v.subset
    (by unfold Cursor.occupation;omega : v.hits.card+(v.occupation+j)=A.s+j))
  inc := by
    intro j _
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have t : Avoids x v.R := fun i hi => Tall.cleanZero hx _ hi (mem_singleton_self i)
    refine ⟨_,(hs j).2 _ hx.1 t _ hy,?_⟩
    rw [f,g]
    exact e.readMul v.subset _ x t y
