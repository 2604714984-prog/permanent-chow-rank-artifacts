module

public import PermR90P5Border.CubicGrid
public import PermR90P5Border.GraphOrder

/-! A common axis and its graph-coordinate algebra for every sub-batch. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Finset IsLocalRing Cubic

def U (swap : Bool) (a : Fin 5) : Finset (Cell 5) := univ.image (cell swap a)

variable {F : Type*} [Field F] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

def X (p : Cell 5 × Cell 5) (i : ↥I) : O := (G i.val).X p.1 p.2

def Y (j : Fin 5) (g : Cell 5) : Order.generated (X G I) :=
  (if g = cell swap a j then 1 else 0) + Order.gen (X G I) (cell swap a j,g)

def bar (j : Fin 5) (g : Cell 5) := Order.red (X G I) (Y G I j g)

def Regular : Prop :=
  ∃ z : Fin 5 → Order.Fiber (X G I),
    (∀ j r c, bar G I j (cell swap r c) = if c = j then z r else 0) ∧
    ∀ r, r ≠ a → z r ^ 2 = 0

def Exceptional : Prop :=
  ∃ c, ∀ u ∈ Order.rad (X G I), ∀ r, r ≠ a → u * bar G I c (cell swap r c) = 0

end PermR90P5Border.Bridge.Axis

