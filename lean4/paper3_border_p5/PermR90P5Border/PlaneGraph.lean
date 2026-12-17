module

public import PermR90P5Border.GenericRanks
public import PermR90P5Border.TableTwist

/-! Integral graphs over the actual coordinate planes, including genuinely
distinct graphs with identical special fibers. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Module LinearMap IsLocalRing
variable {F : Type*} [Field F]

structure PlaneGraph (T : Table F 5 15) (O : ValuationSubring F) (i : Fin 15)
    (U : Finset (Cell 5)) where
  X : Cell 5 → Cell 5 → O
  vanish : ∀ u z, residue O (X u z) = 0
  inside : ∀ u z, z ∈ U → X u z = 0
  outside : ∀ u z, u ∉ U → X u z = 0
  basis : ∀ u ∈ U, (fun z => (if z = u then 1 else 0) + (X u z : F)) ∈ planes T {i}
  graph : ∀ v ∈ planes T {i}, ∀ z ∉ U, v z = ∑ u ∈ U, v u * (X u z : F)

end PermR90P5Border.Bridge

