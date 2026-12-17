module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset Metric
noncomputable section
namespace Perm86.P1

abbrev Slice (N k : ℕ) := {A : Finset (Fin N) // A.card = k}

structure RowBasis (N D : ℕ) where
  rows : ℕ
  entry : Fin rows → Slice N D → ℂ
  independent : LinearIndependent ℂ entry

def independentCols {N D : ℕ} (E : RowBasis N D) (I : Finset (Slice N D)) : Prop :=
  LinearIndependent ℂ (fun A : I => fun i => E.entry i A.val)

def degVec {N D : ℕ} (I : Finset (Slice N D)) (i : Fin N) : ℝ :=
  ∑ A ∈ I, if i ∈ A.val then 1 else 0

def degreeSet {N D : ℕ} (E : RowBasis N D) : Set (Fin N → ℝ) :=
  degVec '' {I | independentCols E I}

def dot {N : ℕ} (x y : Fin N → ℝ) : ℝ := ∑ i, x i * y i

/- Separation on any finite set, including retained sites in P2. -/
namespace FiniteSeparation

variable {α : Type} [Fintype α] [DecidableEq α]
def scalarPair (x y : α → ℝ) : ℝ := ∑ i, x i * y i

theorem dualDot (f : StrongDual ℝ (α → ℝ)) (v : α → ℝ) :
    scalarPair (fun i => f (Pi.single i 1)) v = f v := by
  have e : (∑ i, v i • (Pi.single i 1 : α → ℝ)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← e, map_sum]
  simp [scalarPair, mul_comm]

theorem strictInterior {S : Set (α → ℝ)} (hs : S.Finite) (hn : S.Nonempty)
    (p : α → ℝ) (dir : ∀ ξ ≠ 0, ∃ a ∈ S, scalarPair ξ p < scalarPair ξ a) :
    p ∈ interior (convexHull ℝ S) := by
  let W : Set ((α → ℝ) × (α → ℝ)) :=
    ⋃ a ∈ S, {z | scalarPair z.2 z.1 < scalarPair z.2 a}
  have ho : IsOpen W := by
    refine isOpen_iUnion fun a => isOpen_iUnion fun _ => isOpen_lt ?_ ?_ <;>
      unfold scalarPair <;> fun_prop
  have hw : ({p} : Set (α → ℝ)) ×ˢ sphere (0 : α → ℝ) 1 ⊆ W := by
    rintro ⟨y, u⟩ ⟨hy,hu⟩
    change y = p at hy
    subst y
    have h : u ≠ 0 := by
      intro he
      simp [he] at hu
    obtain ⟨a,ha,hlt⟩ := dir u h
    exact Set.mem_iUnion₂.mpr ⟨a,ha,hlt⟩
  obtain ⟨U,V,hU,_,hp,hV,sub⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hw
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (hU.mem_nhds (hp (Set.mem_singleton p))) ?_)
  intro y hy
  by_contra he
  obtain ⟨f,b,hb,hby⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (hs.isCompact_convexHull ℝ).isClosed he
  let u : α → ℝ := fun i => f (Pi.single i 1)
  have pos : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    intro e
    have h0 : ∀ v, f v = 0 := fun v => by
      rw [← dualDot]; change scalarPair u v = 0; simp [e, scalarPair]
    obtain ⟨a,ha⟩ := hn
    exact (lt_irrefl 0) (by simpa [h0] using (hb a (subset_convexHull ℝ S ha)).trans hby)
  have hv : ‖u‖⁻¹ • u ∈ sphere (0 : α → ℝ) 1 := by
    simp [norm_smul, pos.ne']
  obtain ⟨a,ha,hlt⟩ := Set.mem_iUnion₂.mp (sub (show (y, ‖u‖⁻¹ • u) ∈ U ×ˢ V from
    ⟨hy, hV hv⟩))
  have heq (v) : scalarPair (‖u‖⁻¹ • u) v = ‖u‖⁻¹ * f v := by
    rw [← dualDot f v]
    simp [scalarPair, u, mul_sum, mul_assoc]
  change scalarPair (‖u‖⁻¹ • u) y < scalarPair (‖u‖⁻¹ • u) a at hlt
  rw [heq, heq] at hlt
  exact (not_lt.mpr ((hb a (subset_convexHull ℝ S ha)).trans hby).le)
    (lt_of_mul_lt_mul_left hlt (by positivity))

end FiniteSeparation

theorem dualDot {N : ℕ} (f : StrongDual ℝ (Fin N → ℝ)) (v : Fin N → ℝ) :
    dot (fun i => f (Pi.single i 1)) v = f v :=
  FiniteSeparation.dualDot f v

theorem strictInterior {N : ℕ} {S : Set (Fin N → ℝ)} (hs : S.Finite) (hn : S.Nonempty)
    (p : Fin N → ℝ) (dir : ∀ ξ ≠ 0, ∃ a ∈ S, dot ξ p < dot ξ a) :
    p ∈ interior (convexHull ℝ S) :=
  FiniteSeparation.strictInterior hs hn p dir

theorem interiorSeparation {N D : ℕ} (hd : 1 ≤ D ∧ D ≤ N) (E : RowBasis N D)
    (γ : ℝ) (_hγ : 0 < γ)
    (dir : ∀ ξ ≠ 0, ∃ I, independentCols E I ∧
      dot ξ (fun _ => γ*(N:ℝ)^(D-1)) < dot ξ (degVec I)) :
    (fun _ => γ*(N:ℝ)^(D-1) : Fin N → ℝ) ∈ interior (convexHull ℝ (degreeSet E)) := by
  apply strictInterior ((Set.toFinite _).image degVec)
  · have : NeZero N := ⟨by omega⟩
    obtain ⟨I,hI,_⟩ := dir 1 one_ne_zero
    exact ⟨_, I,hI,rfl⟩
  intro ξ hξ
  obtain ⟨I,hI,he⟩ := dir ξ hξ
  exact ⟨_, ⟨I,hI,rfl⟩,he⟩

end Perm86.P1
