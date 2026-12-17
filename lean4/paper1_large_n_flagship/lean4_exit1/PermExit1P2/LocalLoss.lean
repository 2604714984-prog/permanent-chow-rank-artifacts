module

public import PermExit1P2.ChartProduct

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

theorem killSite {x : Layer K m 1} {i : Fin m} (h : site x i = 0) :
    wordProject K 1 i x = 0 := by
  funext S
  by_cases l : i ∈ S.val
  · have k : S = ⟨{i},by simp⟩ := Subtype.ext (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr l) (by rw [card_singleton,S.property])).symm
    rw [k]
    simpa [wordProject,site] using h
  simp [wordProject,l]

theorem pureSupported {Y : Space K m s} {i : Fin m} {a : Bool} (h : pureSide Y i a) :
    Supported {i} (if a then {i} else ∅) Y := by
  intro y hy S nz
  have e := congrFun (h y hy) S
  cases a <;> by_cases hi : i ∈ S.val <;> simp [wordProject,hi,nz] at e ⊢
  exact nz e.symm

theorem repinPrice {X : Space K m 1} {M : Parent K m} (a : matchesRank M X)
    (R : Flags m) (q : ℕ) : defectMean M R q = siteDefect X R q := by
  unfold matchesRank at a
  simp only [defectMean,totalMean,nullity,siteDefect,a]

variable [CharZero K] {J : P2BridgeInterface K m} {v : CommonNode J s b}
    {ε : ℝ} {i : Fin m}

theorem localLoss (g : ∀ j, Tiny.coefficients J j) (f : ∀ j, Neighbor v.X j)
    (lo : 0 < s) (hi : s+b < m)
    (cap : ∀ k t, (k=m ∨ k=m-1) → s-1 ≤ t → t < s+b →
      ∀ R ∈ ({∅,{i}} : Finset (Flags m)),
      let q := adjacentSize k t
      siteDefect v.X R q/q ≤ ε) : ParentAndRepinLoss v i ε := by
  constructor
  · intro j hj
    have t : acts v.X ∅ (v.Y j) (v.Y (j+1)) := by
      intro x hx _ y hy
      rw [← g]
      exact v.inc j hj x hx y hy
    have h := f (s+j) ∅ ∅ (empty_subset _) (s+j) (by simp) (by simp;omega)
      _ _ (by intro _ _ _ _;simp) t
    simp only [card_empty,Nat.sub_zero] at h
    exact h.trans (add_le_add le_rfl (cap _ _ (Or.inl rfl) (by omega) (by omega) ∅ (by simp)))
  intro j hj a U hu
  let Z := map₂ (J.mul 1 (s+j)) (noSite v.X i) U
  have t : acts v.X {i} U Z := by
    intro x hx z y hy
    rw [← g]
    have k : x ∈ noSite v.X i := ⟨hx,LinearMap.mem_ker.mpr (killSite (z i (by simp)))⟩
    exact apply_mem_map₂ _ k hy
  let l := if a then s+j-1 else s+j
  have e : l+1 = if a then s+(j+1)-1 else s+(j+1) := by unfold l;split <;> omega
  have r : s-1 ≤ l ∧ l < s+b := by unfold l;split <;> omega
  have h := f _ {i} (if a then {i} else ∅) (by split <;> simp) l (by unfold l;split <;> simp; omega)
    (by rw [card_singleton];omega) _ _ (pureSupported hu) t
  simp only [card_singleton] at h
  have w := h.trans (add_le_add le_rfl (cap _ _ (Or.inr rfl) r.1 r.2 {i} (by simp)))
  rw [e] at w
  exact w
