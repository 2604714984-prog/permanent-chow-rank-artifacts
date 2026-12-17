module

public import PermExit1P2.Powers
public import PermExit1P2.HeadCosts
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {n s j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}

namespace Tiny

abbrev Op (K : Type u) (d : ℕ) := Fin d → K
abbrev First (K : Type u) (n : ℕ) := Fin n × Fin n → K

def test {b c : ℕ} (M : First K n →ₗ[K] Op K b →ₗ[K] Op K c) (g : Module.Dual K (Op K c)) :
    First K n →ₗ[K] Module.Dual K (Op K b) where
  toFun x := g.comp (M x)
  map_add' x y := by ext;simp
  map_smul' x y := by ext;simp

/-- 在四个物理次数任选坐标。board 是 F1 的棋盘秩在完美配对下的对偶表述。 -/
structure Board (A : LocalInput I L n2) (j : ℕ) where
  d₂ : ℕ
  d : ℕ
  next : ℕ
  last : ℕ
  phys : Submodule K (Op K d₂)
  single : First K n →ₗ[K] Layer K n 1
  quad : Op K d₂ →ₗ[K] Layer K n 2
  middle : Op K d →ₗ[K] Layer K n j
  succ : Op K next →ₗ[K] Layer K n (j+1)
  top : Op K last →ₗ[K] Layer K n (j+2)
  one : First K n →ₗ[K] Op K next →ₗ[K] Op K last
  two : Op K d₂ →ₗ[K] Op K d →ₗ[K] Op K last
  reduction : phys.map quad = A.J
  midImage : LinearMap.range middle = I.phi L j
  topImage : LinearMap.range top = I.phi L (j+2)
  evalOne : ∀ x y, top (one x y) = I.mul 1 (j+1) (single x) (succ y)
  evalTwo : ∀ x y, top (two x y) = I.mul 2 j (quad x) (middle y)
  board : j+2 ≤ n → ∀ g : Module.Dual K (Op K last), g ≠ 0 →
    (∀ q ∈ phys, ∀ y, g (two q y)=0) →
      (j+2)^2 ≤ finrank K (LinearMap.range (test one g))

theorem Board.smallRank (p : Board A j) (g : Module.Dual K (Layer K n (j+2))) :
    finrank K (LinearMap.range (test p.one (g.comp p.top))) ≤ n := by
  let f := test p.one (g.comp p.top)
  have h : LinearMap.ker p.single ≤ LinearMap.ker f := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    apply LinearMap.ext
    intro y
    change g (p.top (p.one x y)) = 0
    rw [p.evalOne,hx,map_zero,LinearMap.zero_apply,map_zero]
  have d := layerCap (LinearMap.range p.single)
  rw [Nat.choose_one_right] at d
  have u : finrank K (LinearMap.range p.single) ≤ n := by unfold dim at d;exact_mod_cast d
  have k := Submodule.finrank_mono h
  have a := LinearMap.finrank_range_add_finrank_ker f
  have b := LinearMap.finrank_range_add_finrank_ker p.single
  change finrank K (LinearMap.range f) ≤ n
  omega

theorem Board.full (p : Board A j) (h : n < (j+2)^2) (l : j+2 ≤ n) :
    A.image (I.phi L j) = I.phi L (j+2) := by
  let W := A.image (I.phi L j)
  apply le_antisymm
  · apply map₂_le.mpr
    intro q hq y hy
    rw [← p.reduction] at hq
    rw [← p.midImage] at hy
    obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hq
    obtain ⟨z,rfl⟩ := LinearMap.mem_range.mp hy
    rw [← p.evalTwo,← p.topImage]
    exact LinearMap.mem_range_self _ _
  rw [← p.topImage]
  intro z hz
  obtain ⟨x,rfl⟩ := LinearMap.mem_range.mp hz
  change p.top x ∈ W
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W:=W),mem_dualCoannihilator]
  intro g hg
  suffices e : g.comp p.top = 0 from DFunLike.congr_fun e x
  by_contra e
  apply (not_le.mpr h)
  refine (p.board l _ e ?_).trans (p.smallRank g)
  intro q hq y
  change g (p.top (p.two q y)) = 0
  rw [p.evalTwo]
  rw [mem_dualAnnihilator] at hg
  apply hg
  unfold W LocalInput.image
  rw [← p.reduction,← p.midImage]
  exact apply_mem_map₂ _ (Submodule.mem_map_of_mem hq) (LinearMap.mem_range_self _ _)

