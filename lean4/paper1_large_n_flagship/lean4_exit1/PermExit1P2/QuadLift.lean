module

public import PermExit1P2.QuadPattern
public import PermExit1P2.QuadPath

@[expose] public section
noncomputable section
namespace Perm86.P2.Quad
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {src : P2NumericInterface} {e : EndPlan src}

variable [CharZero K] {s : ℕ} {I : P2BridgeInterface K n}
  {H R : Flags n} {J : Space K n 2} {x : Layer K n 2} {Y : Space K n s}
  {y : Layer K n s} {k : ℕ}

omit [CharZero K] in
theorem pairGrades {C : Word n (s+2)} {p : Edge n × Word n s} (hp : p ∈ pairs C)
    (H : Flags n) : grade H p.2 ≤ grade H C ∧
    (grade H C ≤ grade H p.2 → Disjoint p.1.val H) := by
  obtain ⟨h,d⟩ := (mem_filter.mp hp).2
  have m : p.2.val ∩ H ⊆ C.val ∩ H := by
    rw [← d]
    exact fun i hi => mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  by_cases a : p.2.val ∩ H = C.val ∩ H
  · refine ⟨(congrArg number a).le,fun _ => disjoint_left.mpr ?_⟩
    intro i hi hh
    have g : i ∈ C.val ∩ H := by rw [← d];exact mem_inter.mpr ⟨mem_union_left _ hi,hh⟩
    rw [← a] at g
    exact disjoint_left.mp h hi (mem_inter.mp g).1
  have g : grade H p.2 < grade H C := before (card_lt_card ⟨m,fun u => a (Subset.antisymm m u)⟩)
  exact ⟨g.le,fun u => (g.not_ge u).elim⟩

theorem filteredMul (law : SquareProduct I) (hx : x ∈ clean J R)
    (hy : y ∈ stage H Y k) :
    (∀ C, grade H C < k → I.mul 2 s x y C = 0) ∧
    mask K (s+2) H k (I.mul 2 s x y) =
      I.mul 2 s (restrictMap K (Rᶜ \ H) x) (mask K s H k y) := by
  constructor
  · intro C hc
    rw [law]
    exact sum_eq_zero fun p hp => by rw [hy.2 _ ((pairGrades hp H).1.trans_lt hc),mul_zero]
  funext C
  change (if grade H C = k then I.mul 2 s x y C else 0) = _
  rw [law,law]
  have zero : (0:K) = ∑ _p ∈ pairs C, (0:K) := by simp
  conv_lhs => arg 3;rw [zero]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hd,ha⟩ := pairGrades hp H
  change (if grade H C = k then x p.1*y p.2 else 0) =
    (if p.1.val ⊆ Rᶜ \ H then x p.1 else 0)*(if grade H p.2 = k then y p.2 else 0)
  by_cases z : x p.1 = 0
  · simp [z]
  have hr : p.1.val ⊆ Rᶜ := fun i hi => mem_compl.mpr (fun a => z (cleanZero hx _ a hi))
  by_cases eq : grade H C = grade H p.2
  · have a : p.1.val ⊆ Rᶜ \ H := fun i hi =>
      mem_sdiff.mpr ⟨hr hi,fun h => disjoint_left.mp (ha eq.le) hi h⟩
    simp [eq,a,mul_ite]
  have g : ¬p.1.val ⊆ Rᶜ \ H := by
    intro a
    apply eq
    apply congrArg number
    have d := (mem_filter.mp hp).2.2
    rw [← d]
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun u => (mem_sdiff.mp (a u)).2 h.2),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [ite_eq_right g,zero_mul]
  split
  · rw [hy.2 _ (by omega),mul_zero]
  · rfl

theorem lift (law : SquareProduct I) (Z : Space K n (s+2))
    (h : ∀ w ∈ clean J R, ∀ u ∈ Y, I.mul 2 s w u ∈ Z) (H : Flags n) (k : ℕ) :
    map₂ (I.mul 2 s) (retain (clean J R) (Rᶜ \ H)) (part H Y k) ≤ part H Z k := by
  apply map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨a,b⟩ := filteredMul law hx hy
  exact ⟨_,⟨h x hx y hy.1,a⟩,b⟩

