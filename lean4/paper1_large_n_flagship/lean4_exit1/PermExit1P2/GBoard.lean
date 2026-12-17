module

public import PermExit1P2.GBoardPhysical

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Module LinearMap
universe u
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {L : Parent K n} {n2 : 2 ≤ n}

theorem physicalBoard (n2 : 2 ≤ n) (h : j+2 ≤ n)
    (g : Module.Dual K (Tiny.Op K (finrank K (PermExit1.Op K n (j+2))))) (hg : g ≠ 0)
    (hq : ∀ q ∈ quadSpace K n n2, ∀ y, g (quadProduct K n j q y) = 0) :
    (j+2)^2 ≤ finrank K (range (Tiny.test (firstProduct K n j) g)) := by
  obtain ⟨p,hp⟩ := (PermExit1.polarPair K n (j+2)).surjective
    (g.comp (coords K n (j+2)).toLinearMap)
  have pair (a : PermExit1.Op K n (j+2)) :
      MvPolynomial.constantCoeff (PermExit1.act a.val p.val) = g (coords K n (j+2) a) :=
    DFunLike.congr_fun hp a
  have hp0 : p ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hp
    apply hg
    apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := (coords K n (j+2)).surjective x
    exact DFunLike.congr_fun hp.symm a
  have hk : ∀ q ∈ PermExit1.J_phys K n n2, PermExit1.act q.val p.val = 0 := by
    intro q hq'
    apply detectProduct q p
    intro b
    rw [pair]
    have t := hq _ ⟨q,hq',rfl⟩ (coords K n j b)
    change g (coords K n (j+2) (PermExit1.mulOp ((coords K n j).symm (coords K n j b))
      ((coords K n 2).symm (coords K n 2 q)))) = 0 at t
    rwa [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at t
  let F := (PermExit1.Board.first p).comp (cells K n).toLinearMap
  have hr : range F = range (PermExit1.Board.first p) := by
    unfold F
    rw [range_comp,LinearEquiv.range,Submodule.map_top]
  have hs : ker (Tiny.test (firstProduct K n j) g) ≤ ker F := by
    intro x hx
    rw [mem_ker] at hx ⊢
    apply detectProduct (j:=j+1) (cells K n x) p
    intro b
    rw [pair]
    have t := DFunLike.congr_fun hx (coords K n (j+1) b)
    change g (coords K n (j+2) (PermExit1.mulOp
      ((coords K n (j+1)).symm (coords K n (j+1) b)) (cells K n x))) = 0 at t
    rwa [LinearEquiv.symm_apply_apply] at t
  have sub := Submodule.finrank_mono hs
  have r := PermExit1.board_rank n2 h p hp0 hk
  have a := F.finrank_range_add_finrank_ker
  have b := (Tiny.test (firstProduct K n j) g).finrank_range_add_finrank_ker
  rw [hr] at a
  omega

def board (A : LocalInput (bridge K n) L n2) (j : ℕ) (h : j+2 ≤ n) : Tiny.Board A j where
  d₂ := finrank K (PermExit1.Op K n 2)
  d := finrank K (PermExit1.Op K n j)
  next := finrank K (PermExit1.Op K n (j+1))
  last := finrank K (PermExit1.Op K n (j+2))
  phys := quadSpace K n n2
  single := (PermExit1.phi L 1 (by omega)).comp (cells K n).toLinearMap
  quad := slotImage L 2 n2
  middle := slotImage L j (by omega)
  succ := slotImage L (j+1) (by omega)
  top := slotImage L (j+2) h
  one := firstProduct K n j
  two := quadProduct K n j
  reduction := by
    change ((PermExit1.J_phys K n n2).map (coords K n 2).toLinearMap).map (slotImage L 2 n2) =
      (PermExit1.J_phys K n n2).map (PermExit1.phi L 2 n2)
    rw [← Submodule.map_comp]
    congr 1
    apply LinearMap.ext
    intro x
    simp [slotImage]
  midImage := slotRange L j (by omega)
  topImage := slotRange L (j+2) h
  evalOne := by
    intro x y
    change PermExit1.phi L (j+2) h ((coords K n (j+2)).symm
      (coords K n (j+2) (PermExit1.mulOp ((coords K n (j+1)).symm y) (cells K n x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact PermExit1.phi_mul (j:=j+1) (k:=1) L h ((coords K n (j+1)).symm y) (cells K n x)
  evalTwo := by
    intro x y
    change PermExit1.phi L (j+2) h ((coords K n (j+2)).symm (coords K n (j+2)
      (PermExit1.mulOp ((coords K n j).symm y) ((coords K n 2).symm x)))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact PermExit1.phi_mul L h ((coords K n j).symm y) ((coords K n 2).symm x)
  board := physicalBoard n2

end Perm86.P2.Ground
