module

public import PermExit1P2.DBasis
public import PermExit1P1.Interface
public import PermExit1P2.DConvolve
public import PermExit1P2.DModelP1
public import PermExit1P2.DMix
public import PermExit1P1.TraceBounds

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule Starting
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

variable {l : ℕ} {γ w M : ℝ}

def price (d : ℕ) (c w M : ℝ) : ℝ × ℕ :=
  if h : 1 ≤ d ∧ 0 < c ∧ 0 < w ∧ 0 < M then P1.chosenPair d h.1 c w M h.2 else (1,1)

def pair (d : ℕ) (γ w M : ℝ) := price d (γ/d) w M

def withTrace (a : P2NumericInterface) : P2NumericInterface where
  NZ := a.NZ
  rationalZ := a.rationalZ
  tracePair := price
  tracePos d c w M hd hc hw hM := by
    rw [price,dite_eq_left ⟨hd,hc,hw,hM⟩]
    exact P1.chosenPairPos d hd c w M ⟨hc,hw,hM⟩
  johnsonTriple := a.johnsonTriple

variable [CharZero K]

theorem localBound (W : Space K m d) (V : Space K m j) (hw : balanced W γ)
    (hd : 1 ≤ d) (pos : 0 < γ ∧ 0 < w ∧ 0 < M)
    (hn : (pair d γ w M).2 ≤ n) (win : P1.MomentWindow n m j d l w M) :
    let v := density V
    let τ := (∑ i, Quad.tau V i)/(m*m.choose j:ℝ)
    let C := (pair d γ w M).1
    let z := density (Transport.product W V)
    v - P1.relativeError m j l C v τ ≤ z ∧
      v - P1.relativeError m j l C (1-v) τ - C*((l:ℝ)/m)^2 ≤ z := by
  obtain ⟨Wc,Vc,hv,ht,hi,hz,_⟩ := Transport.toComplex W V
  obtain ⟨a,S,hS,_,hp⟩ := P1.designInput ⟨hd,by have := win.2.2.1;omega⟩
    win.2.2.1 γ pos.1 (rows Wc) (basisInterior W Wc hi hw) Vc
  rw [rowSpace] at hS hp
  have hpos : 0 < γ/d ∧ 0 < w ∧ 0 < M := ⟨div_pos pos.1 (by positivity),pos.2⟩
  rw [pair,price,dite_eq_left ⟨hd,hpos⟩] at hn ⊢
  have h := P1.part1_4 d hd (γ/d) w M hpos n hn m j l win.1 win.2.1 win.2.2.1 win
    S _ (P1.scaledSpace a Vc) hS
  dsimp only at h
  rw [DMix.scaled_mean,DMix.scaled_density] at h
  simp only [ht] at h
  rw [Transport.productP1] at hz
  have eq : P1.densityOf (P1.productSpace (P1.scaledSpace a Wc) (P1.scaledSpace a Vc)) =
      density (Transport.product W V) := by
    unfold P1.densityOf density dim
    rw [hp,hz]
  rw [eq,show density Vc = density V by unfold density dim;rw [hv]] at h
  exact ⟨h.2.1,h.2.2.2⟩

theorem pieceBound {W : Space K n d} {V : Space K n s} {Z : Space K n (s+d)}
    (hm : Rᶜ.card=m) (p : P ⊆ R) (hs : P.card+j=s) (hv : Supported R P V)
    (hw : Tall.target W Rᶜ γ) (hz : Transport.product W V ≤ Z)
    (hd : 1 ≤ d) (pos : 0 < γ ∧ 0 < w ∧ 0 < M)
    (hn : (pair d γ w M).2 ≤ n) (win : P1.MomentWindow n m j d l w M) :
    let v := dim V / m.choose j
    let τ := (∑ i ∈ Rᶜ, Quad.tau V i)/(m*m.choose j:ℝ)
    let C := (pair d γ w M).1
    let z := dim Z / m.choose (j+d)
    v - P1.relativeError m j l C v τ ≤ z ∧
      v - P1.relativeError m j l C (1-v) τ - C*((l:ℝ)/m)^2 ≤ z := by
  rw [card_compl,Fintype.card_fin] at hm
  obtain ⟨e⟩ : Nonempty (Labels R m) := hm ▸ Labels.make R
  have h := localBound (cut e W) (V.map (e.read K p hs)) (reindex e W hw) hd pos hn win
  dsimp only [density] at h
  rw [DMix.sum_read e V p hs hv,e.dimRead p hs hv] at h
  let g := e.read K p (show P.card+(j+d)=s+d by omega)
  have lower := dim_mono ((readProduct e hs W V hv hs p).trans (Submodule.map_mono hz))
  have bound : dim (Z.map g) ≤ dim Z := by
    have q := rankOfMap g Z
    linarith only [q,show 0 ≤ dim (Z ⊓ LinearMap.ker g) by unfold dim;positivity]
  have z := div_le_div_of_nonneg_right (lower.trans bound)
    (Nat.cast_nonneg (α:=ℝ) (m.choose (j+d)))
  exact ⟨h.1.trans z,h.2.trans z⟩

end Perm86.P2.Physical
