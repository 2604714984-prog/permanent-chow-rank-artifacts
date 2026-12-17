module

public import PermR90P5Border.ChosenArc
public import PermR90P5Border.AxisOrder
public import PermR90P5Border.QuadTwist
public import PermR90P5Border.GraphDifference

/-! The common axis and simultaneous uniform leading differences of all
distinct pairs, on the same translated generic table. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset IsLocalRing Quad

theorem Sieve.axis_label {U : Sieve.Grid} (h : Sieve.Axis U) :
    ∃ (swap : Bool) (a : Fin 5), U = Axis.U swap a := by
  rcases h with ⟨a,rfl⟩ | ⟨a,rfl⟩
  · refine ⟨false,a,?_⟩
    ext ⟨i,j⟩
    simp [Axis.U,Cubic.cell,eq_comm]
  · refine ⟨true,a,?_⟩
    ext ⟨i,j⟩
    simp [Axis.U,Cubic.cell,eq_comm]

theorem pair_uniform {K F : Type*} [Field K] [Field F]
    (T : Table F 5 15) (O : ValuationSubring F) [CharZero (ResidueField O)]
    (h : FreeFactors K T) (A : IntegralTable T O) (H : PlaneRecord T O)
    (hp : ∀ I, ∀ p ∈ Heads.family (batch T O 2 I) 2, frontVec (ResidueField O) p ∈ batch T O 2 I)
    {U : Sieve.Grid} (hu : U.card = 5) (hc : ∀ i, CoordinatePlane T O {i} U)
    (G : ∀ i, PlaneGraph T O i U) (hg : Function.Injective (fun i => (G i).X))
    (i j : Fin 15) (hij : i ≠ j) :
    Sieve.Axis U ∧ ∃ D : GraphDelta (G i) (G j), ∃ S, Sieve.Uniform U S D.red := by
  obtain ⟨S,hS,hT⟩ := H {i,j} (by simp [hij])
  obtain ⟨D⟩ := graph_difference (G i) (G j) (hg.ne hij)
  obtain ⟨ha,hs⟩ := D.axis hu (by simpa [hij] using hS) (hc i) (hc j) hT
    (pair_hits T O h A H hij) (hp {i,j})
  exact ⟨ha,D,S,hs⟩

theorem ChosenArc.axis {K : Type*} [Field K] [CharZero K] (C : ChosenArc K) :
    ∃ (swap : Bool) (a : Fin 5)
      (G : ∀ i, PlaneGraph (C.table Quad.weightsR Quad.weightsC) C.ring i (Axis.U swap a)),
      ∀ i j, i ≠ j → ∃ D : GraphDelta (G i) (G j), ∃ S, Sieve.Uniform (Axis.U swap a) S D.red := by
  have := C.charZero
  obtain ⟨U,hu,_,hc,⟨G,hg⟩,_⟩ := C.geometry weightsR weightsC separate
  obtain ⟨A⟩ := C.integral weightsR weightsC
  have hp := pair_uniform (C.table weightsR weightsC) C.ring (C.free weightsR weightsC)
    A (C.coords weightsR weightsC separate) (C.p.hit_rectangles (universal K 5 15)) hu hc G hg
  obtain ⟨swap,a,rfl⟩ := Sieve.axis_label (hp 0 1 (by decide)).1
  exact ⟨swap,a,G,fun i j hij => (hp i j hij).2⟩

end PermR90P5Border.Bridge
