module

public import PermExit1P3.Strict

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Book Module
open scoped Classical
universe u v w z
variable {K : Type u} [Field K] {ι : Type v}
  {E : Type w} [AddCommGroup E] [Module K E]
  {V : Type z} [AddCommGroup V] [Module K V]
  {n : ℕ} {C S M : Finset ι} {w : Book n M}

/-- 输入只取消去 C 的真实算子，输出取互补层。 -/
structure TailMaps (w : Book n M) (C S : Finset ι) (weight : ι → K)
    (E : Type w) [AddCommGroup E] [Module K E] (V : Type z) [AddCommGroup V] [Module K V] where
  target : E →ₗ[K] V
  parent : ι → E →ₗ[K] V
  Z : Submodule K V
  P : Submodule K V
  finite : Module.Finite K (Z ⊓ P : Submodule K V)
  split : Disjoint C S ∧ C ∪ S=M
  action : ∀ f, target f = ∑ i ∈ M, weight i • parent i f
  vanish : ∀ i ∈ C, ∀ f, parent i f = 0
  tail : ∀ i ∈ S, ∀ f, parent i f ∈ Z
  board : ∀ f, target f ∈ P
  gap : (finrank K (LinearMap.range target):ℝ)=w.gap C (primary n)
  contact : (finrank K (Z ⊓ P : Submodule K V):ℝ)=w.c S (n/2+2)

variable {weight : ι → K}
theorem switchOnce (t : TailMaps w C S weight E V) :
    LinearMap.range t.target ≤ t.Z ⊓ t.P := by
  rintro _ ⟨f,rfl⟩
  refine ⟨?_,t.board f⟩
  have eq := (congrArg (fun A => ∑ i ∈ A, weight i • t.parent i f) t.split.2.symm)
  rw [t.action,eq,sum_union t.split.1,sum_eq_zero (s:=C) (fun i hi => by
    rw [t.vanish i hi,smul_zero]),zero_add]
  exact t.Z.sum_mem (fun i hi => t.Z.smul_mem _ (t.tail i hi f))

theorem strictTail55Physical (t : TailMaps w C S weight E V) (c : Entropy28 n)
    (pair : w.Pairing) (width : w.c S (cut n) ≤ S.card*((Nat.pred (n/2+cut n)).choose (cut n):ℝ))
    (height : ∀ i ∈ S, w.H i ≤ d n/2) :
    LinearMap.range t.target ≤ t.Z ⊓ t.P ∧ w.StrictTail C S := by
  let _ := t.finite
  have sub := switchOnce t
  refine ⟨sub,w.strictTail55 c pair ⟨t.split,?_,width,height⟩⟩
  rw [← t.gap,← t.contact]
  exact_mod_cast Submodule.finrank_mono sub

end PermExit1P3
