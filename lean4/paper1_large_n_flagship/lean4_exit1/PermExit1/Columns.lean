module

public import PermExit1.F1
public import PermExit1.Width
public import PermExit1.Depth
public import Mathlib.Algebra.Category.ModuleCat.Basic

/-! Width estimates and common-column readings. Ratios are kept in integer form. -/
@[expose] public section
noncomputable section
namespace PermExit1

open Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ}

section WidthBound
variable (L : Parent K n) (hn : 2 ≤ n) (j : ℕ) (hj : j ≤ n)

def width (L : Parent K n) (h : 1 ≤ n) := finrank K (Phi L 1 h)

include hn in
theorem widthSym :
    ∃ T : (Sym (Fin (width L (by omega : 1 ≤ n))) j → K) →ₗ[K] Phi L j hj,
      Function.Surjective T ∧ Function.Surjective ((inRad L j hj).mkQ.comp T) := by
  obtain ⟨T, h⟩ := width_surj (slotMap L) (slotMap_mul L) (phi L 1 (by omega)) (phi L j hj)
    (embed_phi L _ _) (embed_phi L _ _)
  exact ⟨T, h, (inRad L j hj).mkQ_surjective.comp h⟩

include hn in
theorem widthBoundH :
    Htrue L j hj ≤ finrank K (Phi L j hj) ∧
    finrank K (Phi L j hj) ≤ (width L (by omega) + j - 1).choose j := by
  refine ⟨Nat.le.intro (Htrue_add_inner L j hj), ?_⟩
  exact widthPhi (slotMap L) (slotMap_mul L) (phi L 1 (by omega)) (phi L j hj)
    (embed_phi L _ _) (embed_phi L _ _)

theorem widthRead {U : Type*} [AddCommGroup U] [Module K U] (e : U →ₗ[K] Op K n j) :
    rk ((read L j hj).comp e) ≤ Htrue L j hj :=
  Submodule.finrank_le _

include hn
theorem widthBoundH_zero (h : width L (by omega) = 0) (hp : 0 < j) :
    Htrue L j hj = 0 := by
  have p := widthBoundH L hn j hj
  rw [h, width_zero j hp] at p
  omega

end WidthBound

section Ratios
variable (L : Parent K n) (hn : 2 ≤ n)
include hn

theorem widthBoundH_base : Htrue L 0 (Nat.zero_le _) ≤ 1 := by
  have p := widthBoundH L hn 0 (Nat.zero_le _)
  exact p.1.trans (p.2.trans_eq (width_zero_degree _))

theorem widthBoundH_central (hw : width L (by omega) ≤ n/2) :
    2 * Htrue L (n/2) (by omega) ≤ n.choose (n/2) ∧
    Htrue L (n-n/2) (by omega) = Htrue L (n/2) (by omega) := by
  obtain ⟨p, q⟩ := widthBoundH L hn (n/2) (by omega)
  exact ⟨(Nat.mul_le_mul_left 2 (p.trans q)).trans (width_central hn hw),
    Htrue_complement L _ _⟩

theorem widthBoundH_shifted {r : ℕ} (he : n = 2*r) (hr : 2 ≤ r)
    (hw : width L (by omega) ≤ r) :
    2*(2*r-1) * Htrue L (r-1) (by omega) ≤ (r+1) * n.choose (r-1) ∧
    2*(r+1) ≤ 2*(2*r-1) ∧ Htrue L (r+1) (by omega) = Htrue L (r-1) (by omega) := by
  obtain ⟨p, q⟩ := widthBoundH L hn (r-1) (by omega)
  obtain ⟨b, a⟩ := width_shifted hr hw
  rw [show n.choose (r-1) = (2*r).choose (r-1) from congrArg (fun t : ℕ => t.choose (r-1)) he]
  refine ⟨(Nat.mul_le_mul_left _ (p.trans q)).trans b, a, ?_⟩
  have hc := Htrue_complement L (r-1) (by omega)
  convert hc using 2; omega

end Ratios

variable {ι : Type v}

/-- The valid branch is selected before taking the predecessor degree. -/
abbrev columnSpace (K : Type u) [Field K] (n : ℕ) (tagged : Bool) (j : ℕ) : ModuleCat.{u} K :=
  match tagged with
  | false => ModuleCat.of K (Op K n j)
  | true => if 1 ≤ j ∧ j ≤ n then ModuleCat.of K (Cell n → Op K n (j-1))
            else ModuleCat.of K (Fin 0 → K)

instance columnFinite (tagged : Bool) (j : ℕ) :
    FiniteDimensional K (columnSpace K n tagged j) := by
  cases tagged
  · exact opFinite K n j
  · unfold columnSpace
    by_cases h : 1 ≤ j ∧ j ≤ n
    · rw [ite_eq_left h]
      exact inferInstanceAs (FiniteDimensional K (Cell n → Op K n (j-1)))
    · rw [ite_eq_right h]
      exact inferInstanceAs (FiniteDimensional K (Fin 0 → K))

theorem invalid_column (j : ℕ) (h : ¬(1 ≤ j ∧ j ≤ n)) :
    finrank K (columnSpace K n true j) = 0 := by
  unfold columnSpace
  rw [ite_eq_right h]
  simp

structure EvalFamily (L : ι → Parent K n) (hn : 2 ≤ n) where
  valid : ℕ → Prop
  tagged : Bool
  e : ∀ _i : ι, ∀ j, columnSpace K n tagged j →ₗ[K] Op K n j
  π : ∀ j, columnSpace K n tagged j →ₗ[K] Op K n j
  multQ : ∀ j, j + 2 ≤ n → valid j → valid (j+2) → ∀ Q ∈ J_phys K n hn,
    ∃ μ : columnSpace K n tagged j →ₗ[K] columnSpace K n tagged (j+2),
      ∀ x, (∀ i, e i (j+2) (μ x) = mulOp (e i j x) Q) ∧ π (j+2) (μ x) = mulOp (π j x) Q

def ordinary (L : ι → Parent K n) (hn : 2 ≤ n) : EvalFamily L hn where
  valid j := j ≤ n
  tagged := false
  e _ _ := LinearMap.id
  π _ := LinearMap.id
  multQ _ _ _ _ Q _ := ⟨mulOp.flip Q, fun _ => ⟨fun _ => rfl, rfl⟩⟩

def T0 [Fintype ι] (L : ι → Parent K n) (hn : 1 ≤ n) : Prop :=
  range ((diff hn).flip (target K n)) ≤ ∑ i, range ((diff hn).flip (term (L i)))

structure GridLift [Fintype ι] (L : ι → Parent K n) where
  d : ι → Cell n → Op K n 1
  eq : ∀ g, MvPolynomial.pderiv g (target K n).val = ∑ i, act (d i g).val (term (L i)).val

end PermExit1
