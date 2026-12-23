import PermExit1.Slots
/-! The actual first and second coordinate partials in the original polynomial ring. -/
noncomputable section
namespace Paper1
open PermExit1 MvPolynomial

universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def D1 (F : Poly K n) : Submodule K (Poly K n) :=
  Submodule.span K (Set.range fun g : Cell n => pderiv g F)

def D2 (F : Poly K n) : Submodule K (Poly K n) :=
  Submodule.span K (Set.range fun e : Cell n × Cell n => pderiv e.1 (pderiv e.2 F))

def Cover (L : ι → Parent K n) : Prop :=
  D2 (target K n).val ≤ ⨆ i, D2 (term (L i)).val

def HasCover (K : Type u) [Field K] (n m : ℕ) : Prop :=
  ∃ L : Fin m → Parent K n, Cover L

end Paper1
