module

public import PermExit1P2.TallAlgebra

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}

namespace Grading
variable (g : Grading I)

theorem tower (A : LocalInput I L n2) :
    ∃ Q : QuadraticTower A, ∀ j, g.gr (Q.powerJ j) = g.power (g.gr A.J) j := by
  choose f h using g.liftPower A.J
  let layer := fun (Y : Space K n A.s) j => map₂ (I.mul (2*j) _) (f j) Y
  refine ⟨⟨f,layer,fun _ _ => rfl,?_,?_⟩,h⟩
  · intro Y
    rw [← g.dimension,← g.dimension (A.image Y)]
    unfold layer LocalInput.image
    rw [g.mulEq,g.mulEq,h,g.one]
  intro Y j
  rw [← g.dimension,← g.dimension (A.image (layer Y j))]
  unfold layer LocalInput.image
  rw [g.mulEq,g.mulEq,g.mulEq,h,h,g.step,g.assoc]

theorem linearLayers (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) :
    g.gr (Initial.layers A Y b) = g.conv (g.power (g.gr A.X) b) (g.gr Y) := by
  induction b with
  | zero => rw [g.left];rfl
  | succ b ih => rw [Initial.layers,g.mulEq,ih,g.step,g.assoc]

theorem upper {η : ℝ} (Y : Maximizer A η) (he : 0 ≤ η) (b q : ℕ) (W : Space K n d)
    (hq : 0 < q) (eq : 2*q=d+b)
    (h : g.conv (g.gr W) (g.power (g.gr A.X) b) ≤ g.power (g.gr A.J) q) :
    density (map₂ (I.mul d _) W (Initial.layers A Y.Y b)) ≤
      (1+η)^(q-1)*layerRatio n A.s 2^q/layerRatio n A.s (2*q)*density (A.image Y.Y) := by
  obtain ⟨Q,u⟩ := g.tower A
  have a := highImageDensity Y he Q q hq (Q.layer Y.Y q) le_rfl
  refine le_trans ?_ a
  have l : g.gr (map₂ (I.mul d _) W (Initial.layers A Y.Y b)) ≤ g.gr (Q.layer Y.Y q) := by
    rw [g.mulEq,g.linearLayers,← g.assoc,Q.product,g.mulEq,u]
    exact g.mono h _
  have m := dim_mono l
  rw [g.dimension,g.dimension] at m
  unfold density
  have v : A.s+b+d=A.s+2*q := by omega
  exact (div_le_div_of_nonneg_right m (by positivity)).trans_eq (by rw [v])

/-- F3.absorb13_15 at the chosen universal threshold. -/
def OddInput (src : P2NumericInterface) (A : LocalInput I L n2) : Prop :=
  src.NZ ≤ n → (n:ℝ) ≤ 16*dim (slotSpan L univ) →
    ∃ d, oddDegree d ∧ ∃ Z : Space K n d,
      etaZ*(n:ℚ)^d ≤ finrank K Z ∧
      g.conv (g.gr Z) (g.gr A.X) ≤ g.power (g.gr A.J) ((d+1)/2) ∧
      ∀ b ≥ 3, ∀ k : ℕ,
        let W := g.conv (g.conv (g.power (g.gr Z) (b+1)) (g.gr A.X)) (g.power (g.gr A.J) k)
        g.conv W (g.power (g.gr A.X) b) ≤ g.power (g.gr A.J) (stepsJ b d k) ∧
        2*stepsJ b d k = degreeD b d k+b
