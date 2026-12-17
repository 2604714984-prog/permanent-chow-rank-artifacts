module

public import PermExit1P2.TallLift

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

variable [CharZero K] {I : P2BridgeInterface K n}

theorem cleanProduct (law : Product I) (V : Space K n d) (W : Space K n s) (R : Flags n) :
    map₂ (I.mul d s) (clean V R) (clean W R) ≤ clean (map₂ (I.mul d s) V W) R := by
  apply map₂_le.mpr
  intro x hx y hy
  refine ⟨apply_mem_map₂ _ hx.1 hy.1,LinearMap.mem_ker.mpr ?_⟩
  funext C
  obtain ⟨i,hi,hr⟩ := (mem_filter.mp C.property).2
  change I.mul d s x y C.val = 0
  rw [law]
  apply sum_eq_zero
  intro p hp
  rw [← (mem_filter.mp hp).2.2] at hi
  rcases mem_union.mp hi with h|h
  · rw [cleanZero hx _ hr h,zero_mul]
  rw [cleanZero hy _ hr h,mul_zero]

theorem cleanStack (law : Product I) (V : Space K n d) {W Y : Space K n s}
    (h : W ≤ clean Y R) (k : ℕ) :
    stack I (clean V R) W k ≤ clean (stack I V Y k) R := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact (map₂_le_map₂_right ih).trans (cleanProduct law V (stack I V Y k) R)

theorem projectMul (law : Product I) (x : Layer K n d) (y : Layer K n s) (U : Flags n) :
    mask K (s+d) U (I.mul d s x y) = I.mul d s (mask K d U x) (mask K s U y) := by
  funext C
  change (if C.val ⊆ U then I.mul d s x y C else 0) = _
  rw [law,law]
  have z : (0:K) = ∑ _p ∈ pairs C d s, (0:K) := by simp
  conv_lhs => arg 3;rw [z]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro p hp
  change (if C.val ⊆ U then x p.1*y p.2 else 0) =
    (if p.1.val ⊆ U then x p.1 else 0)*(if p.2.val ⊆ U then y p.2 else 0)
  simp only [← (mem_filter.mp hp).2.2,union_subset_iff]
  split_ifs <;> simp_all

theorem retainMul (law : Product I) (V : Space K n d) (W : Space K n s) (U : Flags n) :
    retain (map₂ (I.mul d s) V W) U = map₂ (I.mul d s) (retain V U) (retain W U) := by
  apply le_antisymm
  · apply map_le_iff_le_comap.mpr
    apply map₂_le.mpr
    intro x hx y hy
    rw [mem_comap,projectMul law]
    exact apply_mem_map₂ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
  apply map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨_,apply_mem_map₂ _ hx hy,projectMul law _ _ _⟩

theorem retainStack (law : Product I) (V : Space K n d) (W : Space K n s) (k : ℕ) (U : Flags n) :
    retain (stack I V W k) U = stack I (retain V U) (retain W U) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact (retainMul law V (stack I V W k) U).trans
      (congrArg (map₂ (I.mul d _) (retain V U)) ih)

theorem retainBlock (law : Product I) (Z : Space K n d) (X : Space K n 1)
    (J : Space K n 2) (b k : ℕ) (U : Flags n) :
    retain (block I b k Z X J) U = block I b k (retain Z U) (retain X U) (retain J U) := by
  unfold block
  rw [retainStack law,retainStack law]

abbrev Ambient (K : Type u) [Field K] (n : ℕ) := Submodule K (Flags n → K)

/-- Structural identities of the homogeneous embedding and slot algebra. -/
structure Grading (I : P2BridgeInterface K n) where
  embed : ∀ j, Layer K n j →ₗ[K] (Flags n → K)
  inj : ∀ j, Function.Injective (embed j)
  conv : Ambient K n → Ambient K n → Ambient K n
  power : Ambient K n → ℕ → Ambient K n
  comm : ∀ V W, conv V W = conv W V
  assoc : ∀ V W Y, conv (conv V W) Y = conv V (conv W Y)
  mono : ∀ {V W}, V ≤ W → ∀ Y, conv V Y ≤ conv W Y
  mul : ∀ d s (V : Space K n d) (W : Space K n s),
    (map₂ (I.mul d s) V W).map (embed (s+d)) = conv (V.map (embed d)) (W.map (embed s))
  unit : Space K n 0
  base : ∀ V, power V 0 = unit.map (embed 0)
  left : ∀ V W, conv (power V 0) W = W
  step : ∀ V j, power V (j+1) = conv V (power V j)

namespace Grading
variable (g : Grading I)

def gr (V : Space K n d) := V.map (g.embed d)

theorem dimension (V : Space K n d) : dim (g.gr V) = dim V := by
  exact congrArg Nat.cast (equivMapOfInjective _ (g.inj d) V).finrank_eq.symm

theorem mulEq (V : Space K n d) (W : Space K n s) :
    g.gr (map₂ (I.mul d s) V W) = g.conv (g.gr V) (g.gr W) := g.mul _ _ _ _

theorem one (V : Ambient K n) : g.power V 1 = V := by
  rw [g.step,g.comm,g.left]

theorem grStack (V : Space K n d) (W : Space K n s) (k : ℕ) :
    g.gr (stack I V W k) = g.conv (g.power (g.gr V) k) (g.gr W) := by
  induction k with
  | zero => rw [g.left];rfl
  | succ k ih =>
    exact (g.mulEq V (stack I V W k)).trans (by rw [ih,g.step,g.assoc])

theorem grBlock (Z : Space K n d) (X : Space K n 1) (J : Space K n 2) (b k : ℕ) :
    g.gr (block I b k Z X J) = g.conv (g.conv (g.power (g.gr Z) (b+1)) (g.gr X))
      (g.power (g.gr J) k) := by
  unfold block
  rw [g.grStack,g.grStack,g.comm]

theorem liftPower (V : Space K n d) (k : ℕ) : ∃ W : Space K n (d*k),
    g.gr W = g.power (g.gr V) k := by
  have e : deg 0 d k = d*k := by rw [degEq,zero_add]
  suffices ∀ j, deg 0 d k = j → ∃ W : Space K n j, g.gr W = g.power (g.gr V) k from this _ e
  rintro _ rfl
  refine ⟨stack I V g.unit k,?_⟩
  rw [g.grStack,g.comm,show g.gr g.unit = g.power (g.gr V) 0 from (g.base _).symm,g.left]
