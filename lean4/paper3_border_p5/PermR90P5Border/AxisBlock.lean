module

public import PermR90P5Border.AxisOrder
public import PermR90P5Border.QuadTwist
public import PermR90P5Border.MixedRank

/-! Quadratic matrix blocks in the common-axis coordinates. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open IsLocalRing Cubic

def block (k : Type*) [CommRing k] (swap : Bool) (r s : Fin 5) :
    (Grid 5 → k) →ₗ[k] (Fin 5 → Fin 5 → k) :=
  LinearMap.pi (fun i => LinearMap.pi (fun j => Quad.coeff k (cell swap r i) (cell swap s j)))

theorem block_apply (k : Type*) [CommRing k] (swap : Bool) (r s : Fin 5)
    (f : Grid 5 → k) (i j : Fin 5) :
    block k swap r s f i j = Quad.coeff k (cell swap r i) (cell swap s j) f := rfl

def S {F : Type*} [Field F] (T : Table F 5 15) (O : ValuationSubring F)
    (I : Finset (Fin 15)) (swap : Bool) (a : Fin 5) :=
  (batch T O 2 I).map (block (ResidueField O) swap a a)

end PermR90P5Border.Bridge.Axis

