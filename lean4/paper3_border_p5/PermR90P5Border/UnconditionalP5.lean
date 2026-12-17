module

public import PermR90P5Border.Classify

/-! The unrestricted border lower bound for the polynomial-table model.
The direct contradiction uses the common partition in Axis.exclude, ending
at Five.clash. The old existential interface is recovered as a corollary. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Rank
open Bridge

variable {K L : Type*} [Field K] [Field L]

/-- The geometric argument needs characteristic zero but no algebraic closure. -/
theorem not_border_fifteen [CharZero L] : ¬ Border L 5 15 := by
  intro hb
  obtain ⟨C⟩ := choose_arc hb
  obtain ⟨swap,a,G,hu⟩ := C.axis
  obtain ⟨D⟩ := C.integral Quad.weightsR Quad.weightsC
  have : CharZero (Ambient L) :=
    field_charZero (C.p.incl.comp (ground L 5 15))
  have := C.charZero
  exact Axis.no_uniform_family G (C.free Quad.weightsR Quad.weightsC) D hu

/-- Compatibility with the original reduction. The stronger negative statement
above was proved independently, without calling Five.no_arc or p5_reduction. -/
theorem border_implies_hasArc [CharZero L] : Border L 5 15 → Five.HasArc :=
  fun hb => (not_border_fifteen hb).elim

/-- The three exact rank assertions in the original model and signature. -/
theorem p5_border_unconditional [CharZero K] [CharZero L] [IsAlgClosed L] (φ : K →+* L) :
    AtRank (Border L 5) 16 ∧ AtRank (Ordinary K 5) 16 ∧ AtRank (ColumnBorder L 5) 16 :=
  p5_reduction φ border_implies_hasArc

/-- The same result for the indicated polynomial-test closure over any two
characteristic-zero fields related by a field homomorphism. -/
theorem p5_border_fields [CharZero K] [CharZero L] (φ : K →+* L) :
    AtRank (Border L 5) 16 ∧ AtRank (Ordinary K 5) 16 ∧ AtRank (ColumnBorder L 5) 16 := by
  have lb (r) (h : Border L 5 r) : 16 ≤ r := by
    by_contra! hlt
    exact not_border_fifteen (border_mono (by omega) h)
  exact ⟨⟨border_upper L (by decide : 2 ≤ 5),lb⟩,
    ⟨ordinary_upper K (by decide : 2 ≤ 5),
      fun r h => lb r (ordinary_border (scalar_extension φ h))⟩,
    ⟨column_upper L (by decide : 2 ≤ 5),fun r h => lb r (tensor_border h)⟩⟩

end PermR90P5Border.Rank

