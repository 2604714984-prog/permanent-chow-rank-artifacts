module

public import PermExit1P3.Budget
public import PermExit1P3.RankSum
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Book Split44 Module
open scoped Classical
universe u v z
variable {ι : Type v} {n : ℕ} {M : Finset ι} {K : Type u} [Field K]

structure DepthMaps (K : Type u) [Field K] (n : ℕ) (a : Bool) where
  columns : ℕ → ℕ
  rows : ℕ → ℕ
  width : ℕ
  T : ∀ j, (Fin (columns j) → K) →ₗ[K] (Fin (rows j) → K)
  A : ∀ j, (Fin (columns j) → K) →ₗ[K] (Fin width → K)
  arm : Submodule K (Fin width → K)

namespace DepthMaps
variable {a : Bool} (m : DepthMaps K n a)

def rangeSum := ⨆ j ∈ sources (endW n a), LinearMap.range (m.A j)
def deeper (j : ℕ) := ⨆ k ∈ sources (endW n a), ⨆ (_ : k < j), LinearMap.range (m.A k)
def reduced (j : ℕ) := (m.deeper j).mkQ.comp (m.A j)
def Dloss : ℝ := armSum n a (fun j =>
  finrank K ((LinearMap.ker (m.reduced j)).map (m.T j)))
def Ucredit (label : ℕ → ℝ) : ℝ :=
  ((finrank K m.arm:ℝ)-finrank K m.rangeSum) + armSum n a (fun j =>
    (finrank K (LinearMap.range (m.T j)):ℝ)-label j +
      finrank K ((LinearMap.ker (m.T j)).map (m.reduced j)))

structure ArmInput (w : Book n M) (C : Finset ι) : Prop where
  sub : ∀ j ∈ sources (endW n a), LinearMap.range (m.A j) ≤ m.arm
  outside : (finrank K m.arm:ℝ) = w.kappa C a
  labelCount : ∀ j ∈ sources (endW n a),
    d n*w.gap C j ≤ layer n j*finrank K (LinearMap.range (m.T j))

theorem armBalance (label : ℕ → ℝ) :
    m.Dloss + finrank K m.arm = m.Ucredit label + armSum n a label := by
  have each (j : ℕ) :
      (finrank K (LinearMap.range (m.reduced j)):ℝ) +
        finrank K ((LinearMap.ker (m.reduced j)).map (m.T j)) =
      (finrank K (LinearMap.range (m.T j)):ℝ) +
        finrank K ((LinearMap.ker (m.T j)).map (m.reduced j)) := by
    exact_mod_cast jointRank (m.reduced j) (m.T j)
  have h := sum_congr (s₁:=sources (endW n a)) rfl (fun j _ => each j)
  rw [sum_add_distrib,sum_add_distrib] at h
  have total : (∑ j ∈ sources (endW n a), (finrank K (LinearMap.range (m.reduced j)):ℝ)) =
      (finrank K m.rangeSum:ℝ) := by
    rw [← Nat.cast_sum]
    exact congrArg Nat.cast (stackedRank m.A (sources (endW n a)))
  unfold Dloss Ucredit armSum
  rw [sum_add_distrib,sum_sub_distrib]
  linarith

theorem creditNonnegative {w : Book n M} {C : Finset ι} (h : m.ArmInput w C) :
    0 ≤ m.Dloss ∧ 0 ≤ m.Ucredit (fun j => d n*(w.gap C j/layer n j)) := by
  have sub : m.rangeSum ≤ m.arm := iSup_le (fun j => iSup_le (h.sub j))
  refine ⟨by unfold Dloss armSum; apply sum_nonneg; intro _ _; positivity,
    add_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Submodule.finrank_mono sub))) ?_⟩
  unfold armSum
  apply sum_nonneg
  intro j hj
  apply add_nonneg _ (Nat.cast_nonneg _)
  apply sub_nonneg.mpr
  have u := sourceLimit a j hj
  have p : primary n ≤ n := by simp [primary,endW]; omega
  have hp := layerPos (u.trans p)
  dsimp only
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm _ (layer n j)]
  exact h.labelCount j hj

theorem depthBalance {w : Book n M} {C : Finset ι} (h : m.ArmInput w C) :
    m.Dloss - m.Ucredit (fun j => d n*(w.gap C j/layer n j)) =
      d n*w.scalar C a-w.kappa C a ∧ m.rangeSum ≤ m.arm := by
  have b := m.armBalance (fun j => d n*(w.gap C j/layer n j))
  rw [h.outside,armSum,← mul_sum] at b
  refine ⟨?_,iSup_le (fun j => iSup_le (h.sub j))⟩
  unfold scalar armSum
  linarith

end DepthMaps

namespace Transport
variable {r : Reads ι n} {ord : Split44 r M} {w : Book n M} (t : Transport ord w)

def B68 (m : ∀ a, DepthMaps K n a) :=
  let delta := fun a => (m a).Dloss -
    (m a).Ucredit (fun j => d n*(w.gap (C r M) j/layer n j))
  delta false+(1-2*power4 n)*delta true+2*power4 n*d n*w.scalar (C r M) true-
    w.T (r.tail M)-d n*(1+t.P₀)

theorem lowerAtOrder (u : t.Data) (m : ∀ a, DepthMaps K n a)
    (input : ∀ a, (m a).ArmInput w (C r M)) :
    G n ≤ M.card ∧ t.budget ≤ 0 ∧ t.B68 m = d n*(t.budget-1) ∧ t.B68 m ≤ -d n := by
  have hp : 0 < d n := by unfold d; exact_mod_cast u.margin.cost.boards.window.mass.1
  have h := t.nonpositive u
  have e : t.B68 m = d n*(t.budget-1) := by
    unfold B68
    dsimp only
    rw [((m false).depthBalance (input false)).1,((m true).depthBalance (input true)).1]
    unfold budget remaining
    field_simp
    ring
  exact ⟨t.lengthBound u,h,e,by rw [e]; nlinarith⟩

end Transport
structure ColumnInput (K : Type u) [Field K] (w : Book n M) (C : Finset ι) where
  maps : (Fin n → K) → ∀ a, DepthMaps K n a
  laws : ∀ γ a, (maps γ a).ArmInput w C

theorem stack56 {w : Book n M} {C : Finset ι} (cols : ColumnInput K w C)
    (γ : Fin n → K) (a : Bool) :
    ∃ m : DepthMaps K n a, m=cols.maps γ a ∧
      m.Dloss - m.Ucredit (fun j => d n*(w.gap C j/layer n j)) =
        d n*w.scalar C a-w.kappa C a ∧ m.rangeSum ≤ m.arm :=
  ⟨cols.maps γ a,rfl,(cols.maps γ a).depthBalance (cols.laws γ a)⟩

end PermExit1P3
