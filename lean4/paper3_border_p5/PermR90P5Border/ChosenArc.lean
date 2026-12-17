module

public import PermR90P5Border.GraphLift
public import PermR90P5Border.TwoPlane

/-! The same valuation, same total sum, and same collection of generic parameters
serve every partition. The 7+8 split and low 5+10 split are genuine batches. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open IsLocalRing Finset Module Five Rank

abbrev Base (K : Type*) [Field K] := GenericField K 5 15
abbrev Ambient (K : Type*) [Field K] := FractionRing (Polynomial (Base K))
variable {K F : Type*} [Field K] [Field F]

/-- All choices of the slow translate are made once. -/
structure ChosenArc (K : Type*) [Field K] where
  first : ValuationSubring (Base K)
  scalar : K →+* first
  sum : IntegralTable (universal K 5 15) first
  p : SlowParameter first (residue first) (Ambient K)
  incl : p.incl = (algebraMap (Polynomial (Base K)) _).comp Polynomial.C
  param : p.t = algebraMap (Polynomial (Base K)) _ Polynomial.X

theorem choose_arc (hb : Border K 5 15) : Nonempty (ChosenArc K) := by
  obtain ⟨O,ι,_,⟨A⟩⟩ := border_valuation hb
  obtain ⟨p,hp,ht⟩ := slowParameter_explicit O (residue O) residue_surjective
  exact ⟨⟨O,ι,A,p,hp,ht⟩⟩

namespace ChosenArc
variable (C : ChosenArc K) (a b : Fin 5 → ℕ)

def table : Table (Ambient K) 5 15 := C.p.twist a b (universal K 5 15)

abbrev ring := C.p.ring

theorem integral : Nonempty (IntegralTable (C.table a b) C.ring) :=
  C.p.integral_twist a b C.sum

theorem free : FreeFactors K (C.table a b) := by
  apply free_scale _ (free_universal K 5 15) _ _ (IsFractionRing.injective
    (Polynomial (Base K)) (Ambient K)) (cellWeight a b)
  intro i j g
  simp only [table,SlowParameter.twist,SlowParameter.scale,C.incl,C.param,RingHom.comp_apply]

theorem charZero [CharZero K] : CharZero (ResidueField C.ring) := by
  have : CharZero (ResidueField C.first) := residue_charZero C.scalar
  exact field_charZero C.p.res

theorem coords (hw : Function.Injective (cellWeight a b)) (I : Finset (Fin 15))
    (hi : I.card ≤ 5) :
    ∃ U, U.card = I.card * 5 ∧ CoordinatePlane (C.table a b) C.ring I U := by
  obtain ⟨s,hs,hc⟩ := C.p.plane_coordinates a b (universal K 5 15) hw I
  exact ⟨s, hs.trans (planes_rank _ (free_universal K 5 15) I hi), hc⟩
end ChosenArc

variable (T : Table F 5 15) (O : ValuationSubring F) (h : FreeFactors K T)
  (A : IntegralTable T O)

include h in
theorem budget2 (I : Finset (Fin 15)) (hi : I.card ≤ 10) :
    loss T O 2 I + hits T O 2 I = 10 * I.card :=
  (budget_eq T O h I hi (by decide : 2 ≤ 2)).trans (Nat.mul_comm _ _)

include h A in
theorem seven_cut [CharZero (ResidueField O)] {B : Finset (Fin 15)} (hb : B.card = 7) :
    loss T O 2 B ≤ 11 ∨ loss T O 2 Bᶜ ≤ 11 := by
  have hc : Bᶜ.card = 8 := by simp [card_compl,hb]
  have hs := seven_eight (cut T O A isCompl_compl hb hc) (batch_shadow T O B)
  change 10*7 - hits T O 2 B ≤ 11 ∨ 10*8 - hits T O 2 Bᶜ ≤ 11 at hs
  have h1 := budget2 T O h B (by omega)
  have h2 := budget2 T O h Bᶜ (by omega)
  omega

include h A in
theorem low_five [CharZero (ResidueField O)] :
    ∃ I : Finset (Fin 15), I.card = 5 ∧ loss T O 2 I ≤ 11 := by
  obtain ⟨B,_,hb⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 15)))
    (by simp : 7 ≤ _)
  have hc : Bᶜ.card = 8 := by simp [card_compl,hb]
  rcases seven_cut T O h A hb with hb' | hc'
  · obtain ⟨I,hi,hc⟩ := exists_subset_card_eq (s := B) (show 5 ≤ _ by omega)
    exact ⟨I, hc, (loss_mono T O 2 hi).trans hb'⟩
  · obtain ⟨I,hi,hs⟩ := exists_subset_card_eq (s := Bᶜ) (show 5 ≤ _ by omega)
    exact ⟨I, hs, (loss_mono T O 2 hi).trans hc'⟩

/-- Every pair is taken from the same fifteen generic parents. -/
def PlaneRecord (T : Table F 5 15) (O : ValuationSubring F) :=
  ∀ I : Finset (Fin 15), I.card ≤ 5 → ∃ U, U.card = I.card * 5 ∧ CoordinatePlane T O I U

variable (H : PlaneRecord T O) [CharZero (ResidueField O)]

include H h in
theorem nine_floor {I : Finset (Fin 15)} (hi : I.Nonempty) : 9 ≤ loss T O 2 I := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨U,hu,hU⟩ := H {i} (by simp)
  have h1 := single_hits_le hU (by simpa using hu)
  have h2 := budget2 T O h {i} (by simp)
  rw [card_singleton] at h2
  exact le_trans (by omega) (loss_mono T O 2 (singleton_subset_iff.mpr hi))

include H h A in
theorem small_loss {I : Finset (Fin 15)} (hi : I.card ≤ 9) :
    loss T O 2 I ≤ 12 := by
  obtain ⟨B,his,_,hb⟩ := exists_subsuperset_card_eq (subset_univ I) hi (by simp)
  have hc : Bᶜ.card = 6 := by simp [card_compl,hb]
  have hu := nine_floor T O h H (I := Bᶜ) (card_pos.mp (by omega))
  have h1 := budget2 T O h B (by omega)
  have h2 := budget2 T O h Bᶜ (by omega)
  have hs := nine_leak (cut T O A isCompl_compl hb hc)
    (by change 9 ≤ 10*6 - hits T O 2 Bᶜ; omega) (batch_shadow T O B)
  change 10*9 - hits T O 2 B ≤ 12 at hs
  exact (loss_mono T O 2 his).trans (by omega)

include H h A in
theorem pair_hits {i j : Fin 15} (hij : i ≠ j) :
    8 ≤ hits T O 2 {i,j} := by
  have hi : ({i,j} : Finset (Fin 15)).card = 2 := by simp [hij]
  have hl := small_loss T O h A H (I := {i,j}) (by omega)
  have hb := budget2 T O h {i,j} (by omega)
  omega

include H h A in
theorem pair_class {i j : Fin 15} (hij : i ≠ j) {U V : Sieve.Grid}
    (hu : U.card = 5) (hv : V.card = 5)
    (hU : CoordinatePlane T O {i} U) (hV : CoordinatePlane T O {j} V) :
    U = V ∧ (Sieve.Axis U ∨ Sieve.Cross U) := by
  obtain ⟨S,hs,hS⟩ := H {i,j} (by simp [hij])
  obtain ⟨D,hd,hD⟩ := two_plane_fits hS hU hV
  exact ten_sieve (by simpa [hij] using hs) hu hv (hU.mono hS (by simp))
    (hV.mono hS (by simp)) (hd.symm ▸ pair_hits T O h A H hij) hD

include H h A in
theorem common_plane :
    ∃ U, U.card = 5 ∧ (Sieve.Axis U ∨ Sieve.Cross U) ∧
      ∀ i, CoordinatePlane T O {i} U := by
  obtain ⟨U,hu,hU⟩ := H {0} (by simp)
  obtain ⟨V,hv,hV⟩ := H {1} (by simp)
  simp only [card_singleton,one_mul] at hu hv
  refine ⟨U, hu, (pair_class T O h A H (by decide : (0 : Fin 15) ≠ 1) hu hv hU hV).2,
    fun i => ?_⟩
  by_cases hi : i = 0
  · exact hi.symm ▸ hU
  obtain ⟨W,hw,hW⟩ := H {i} (by simp)
  rw [← (pair_class T O h A H hi (by simpa using hw) hu hW hU).1]
  exact hW

/-- The two choice steps use a single translated table, even on the boundary.
There is no hypothesis on the pole orders or on a limiting graph. -/
theorem ChosenArc.geometry [CharZero K] (C : ChosenArc K) (a b : Fin 5 → ℕ)
    (hw : Function.Injective (cellWeight a b)) :
    let t := C.table a b
    ∃ U, U.card = 5 ∧ (Sieve.Axis U ∨ Sieve.Cross U) ∧
      (∀ i, CoordinatePlane t C.ring {i} U) ∧
      (∃ G : ∀ i, PlaneGraph t C.ring i U, Function.Injective (fun i => (G i).X)) ∧
      ∃ I : Finset (Fin 15), I.card = 5 ∧ loss t C.ring 2 I ≤ 11 := by
  let t := C.table a b
  have := C.charZero
  obtain ⟨D⟩ := C.integral a b
  obtain ⟨U,hu,hc,hU⟩ := common_plane t C.ring (C.free a b) D (C.coords a b hw)
  let G := fun i => Classical.choice (plane_graph_exists C.ring t i U (hU i))
  refine ⟨U, hu, hc, hU, ⟨G, fun i j he => ?_⟩, low_five t C.ring (C.free a b) D⟩
  by_contra hne
  exact graph_ne C.ring t i U (C.free a b) hne (G i) (G j) he

end PermR90P5Border.Bridge

