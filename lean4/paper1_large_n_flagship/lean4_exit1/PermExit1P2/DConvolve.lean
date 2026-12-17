module

public import PermExit1P2.DChart

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule Starting
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

open Tall (pairs)
variable (e : Labels R m) (p : P ⊆ R) (hs : P.card+j=s)

theorem pairIff (C : Word m (j+d)) (A : Word m d) (B : Word m j) :
    (e.extend (empty_subset R) (zero_add d) A,e.extend p hs B) ∈
      pairs (e.extend p (show P.card+(j+d)=s+d by omega) C) d s ↔ (A,B) ∈ pairs C d j := by
  simp only [pairs,mem_filter,mem_univ,true_and]
  simp only [true_and,Labels.extend,empty_union,
    disjoint_union_right,(e.disj p A.val).symm,disjoint_map]
  have a := e.disj p (A.val ∪ B.val)
  have b := e.disj p C.val
  rw [union_left_comm,← map_union]
  have h : P ∪ (A.val ∪ B.val).map e.f = P ∪ C.val.map e.f ↔ A.val ∪ B.val = C.val := by
    refine ⟨fun z => map_injective e.f ?_,fun z => by rw [z]⟩
    ext i
    by_cases hi : i ∈ P
    · exact iff_of_false (disjoint_left.mp a hi) (disjoint_left.mp b hi)
    simpa only [mem_union,hi,false_or] using Finset.ext_iff.mp z i
  rw [h]

theorem readMul (C : Word m (j+d)) (x : Layer K n d) (y : Layer K n s)
    (hy : ∀ T, y T ≠ 0 → T.val ∩ R = P) :
    Transport.convolution K m d j (e.read K (empty_subset R) (zero_add d) x) (e.read K p hs y) C =
    e.read K p (show P.card+(j+d)=s+d by omega) (Transport.convolution K n d s x y) C := by
  let f := (liftWord e (empty_subset R) (zero_add d)).prodMap (liftWord e p hs)
  let C' := e.extend p (show P.card+(j+d)=s+d by omega) C
  change (∑ a ∈ pairs C d j, x (f a).1 * y (f a).2) = ∑ a ∈ pairs C' d s, x a.1 * y a.2
  rw [← sum_map (pairs C d j) f (fun a => x a.1 * y a.2)]
  apply sum_subset
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_map.mp ha
    exact (pairIff e p hs C b.1 b.2).mpr hb
  rintro ⟨A,B⟩ ha hn
  by_cases z : y B = 0
  · exact mul_eq_zero_of_right _ z
  exfalso
  have hb := hy B z
  have hA : A.val ∩ R = ∅ := by
    obtain ⟨k,v⟩ := (mem_filter.mp ha).2
    change A.val ∪ B.val = P ∪ C.val.map e.f at v
    apply disjoint_iff_inter_eq_empty.mp
    apply disjoint_left.mpr
    intro i hi hr
    have a : i ∈ P ∪ C.val.map e.f := v ▸ mem_union_left _ hi
    rcases mem_union.mp a with u|u
    · rw [← hb] at u
      exact disjoint_left.mp k hi (mem_inter.mp u).1
    exact mem_compl.mp (e.subset _ u) hr
  obtain ⟨X,hX⟩ := e.covers (empty_subset R) (zero_add d) A hA
  obtain ⟨Y,hY⟩ := e.covers p hs B hb
  exact hn (mem_map.mpr ⟨(X,Y),(pairIff e p hs C X Y).mp (by rw [hX,hY];exact ha),Prod.ext hX hY⟩)

theorem readProduct (W : Space K n d) (V : Space K n s) (h : Supported R P V)
    (hs : P.card+j=s) (p : P ⊆ R) :
    Transport.product (cut e W) (V.map (e.read K p hs)) ≤
      (Transport.product W V).map (e.read K p (show P.card+(j+d)=s+d by omega)) := by
  apply map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,apply_mem_map₂ _ hx hy,(funext fun C => readMul e p hs C x y (h y hy)).symm⟩

end Perm86.P2.Physical
