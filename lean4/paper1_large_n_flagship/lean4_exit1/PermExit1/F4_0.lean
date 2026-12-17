module

public import PermExit1.F4Shadow

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def WeightLaw (K : Type u) [Field K] (n : ℕ) : Prop :=
  ∀ (_ : 3 ≤ n) (d : Fin n → Kˣ) (w : SigmaN n → K) (o : Bool),
    (∑ s, w s • signTerm s d o = target K n) ↔
      ∀ s, (G n : K) * (∏ a, (d a : K)) * w s = ∏ a, rowSign K s a

end PermExit1.F4_0
