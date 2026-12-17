module

public import PermExit1P2.Chart
public import PermExit1P2.DModelExt

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule Starting
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

def localSet (W : Space K m d) :=
  (fun I : Finset (Word m d) => fun i : Fin m => ∑ A ∈ I, if i ∈ A.val then (1:ℝ) else 0) ''
    {I | LinearIndepOn K (Tall.col W) (↑I : Set (Word m d))}

def balanced (W : Space K m d) (γ : ℝ) :=
  (fun _ : Fin m => γ*(m:ℝ)^(d-1)) ∈ interior (convexHull ℝ (localSet W))

variable (e : Labels R m)

def liftWord (p : P ⊆ R) (hs : P.card+j=s) : Word m j ↪ Word n s where
  toFun := e.extend p hs
  inj' := by
    intro A B h
    apply Subtype.ext
    apply map_injective e.f
    have eq := congrArg Subtype.val h
    change P ∪ A.val.map e.f = P ∪ B.val.map e.f at eq
    ext i
    have a := e.disj p A.val
    have b := e.disj p B.val
    have z := Finset.ext_iff.mp eq i
    simp only [mem_union] at z
    by_cases q : i ∈ P
    · exact iff_of_false (disjoint_left.mp a q) (disjoint_left.mp b q)
    simpa only [q,false_or] using z

def cut (W : Space K n d) := W.map (e.read K (empty_subset R) (zero_add d))

theorem pullIndep (W : Space K n d) (I : Finset (Word m d))
    (h : LinearIndepOn K (Tall.col W)
      (↑(I.map (liftWord e (empty_subset R) (zero_add d))) : Set (Word n d))) :
    LinearIndepOn K (Tall.col (cut e W)) (↑I : Set (Word m d)) := by
  let f := liftWord e (empty_subset R) (zero_add d)
  let g : I → (I.map f) := fun x => ⟨f x,mem_map.mpr ⟨x,x.property,rfl⟩⟩
  let T : W →ₗ[K] (cut e W) :=
    (e.read K (empty_subset R) (zero_add d)).submoduleMap W
  let F : Dual K (cut e W) →ₗ[K] Dual K W := LinearMap.dualMap T
  apply LinearIndependent.of_comp F
  exact h.comp g (fun _ _ z => Subtype.ext (f.injective (congrArg Subtype.val z)))

def permute (e : Labels R m) : Fin m ≃ ↥(Rᶜ) :=
  Equiv.ofBijective (fun i => ⟨e.f i,mem_compl.mpr (e.fresh i)⟩) (by
    refine ⟨fun _ _ h => e.f.injective (congrArg Subtype.val h),fun i => ?_⟩
    have h : i.val ∈ univ.map e.f := by simp only [e.onto,i.property]
    obtain ⟨j,_,a⟩ := mem_map.mp h
    exact ⟨j,Subtype.ext a⟩)

theorem reindex (W : Space K n d) {γ : ℝ} (h : Tall.target W Rᶜ γ) :
    balanced (cut e W) γ := by
  let F := LinearEquiv.funCongrLeft ℝ ℝ (permute e)
  have sub : F.toLinearMap '' Tall.hullSet Rᶜ W ⊆ localSet (cut e W) := by
    rintro _ ⟨_,⟨I,⟨hi,hli⟩,rfl⟩,rfl⟩
    let f := liftWord e (empty_subset R) (zero_add d)
    let J := univ.filter fun A => f A ∈ I
    have eq : J.map f = I := by
      ext A
      constructor
      · rintro ha
        obtain ⟨B,hB,rfl⟩ := mem_map.mp ha
        exact (mem_filter.mp hB).2
      intro ha
      have hh : A.val ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp
        (disjoint_left.mpr fun _ a b => mem_compl.mp ((mem_filter.mp (hi ha)).2 a) b)
      obtain ⟨T,hT⟩ := e.covers (empty_subset R) (zero_add d) A hh
      exact mem_map.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,by rw [show f T = A from hT];exact ha⟩,hT⟩
    refine ⟨J,pullIndep e W J (by rw [show J.map _ = I from eq];exact hli),?_⟩
    funext i
    change _ = Tall.degrees Rᶜ I (permute e i)
    rw [← eq,Tall.degrees,sum_map]
    apply sum_congr rfl
    intro A _
    change _ = if e.f i ∈ ∅ ∪ A.val.map e.f then 1 else 0
    simp
  have hh := Set.mem_image_of_mem F.toLinearMap h
  rw [show ⇑F.toLinearMap = ⇑F.toContinuousLinearEquiv.toHomeomorph from rfl,
      Homeomorph.image_interior] at hh
  change F.toLinearMap (fun _ => γ*((Rᶜ).card:ℝ)^(d-1)) ∈ interior (F.toLinearMap '' convexHull ℝ (Tall.hullSet Rᶜ W)) at hh
  rw [LinearMap.image_convexHull] at hh
  have hm : (Rᶜ).card = m := by rw [← e.onto,card_map,card_univ,Fintype.card_fin]
  unfold balanced
  rw [hm] at hh
  exact interior_mono (convexHull_mono sub) hh

end Perm86.P2.Physical
