module

public import PermExit1P2.SameDirection

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

theorem chooseNormalize {m s j : ℕ} (hi : s+j+1 < m) (y z : ℝ) :
    (y-z)/(m-1).choose (s+j+1) =
      ((s:ℝ)+j+1)/(m-1-s-j:ℝ)*(y/(m-1).choose (s+j)-z/(m-1).choose (s+j)) := by
  have a : (0:ℝ) < (m-1).choose (s+j+1) := by exact_mod_cast Nat.choose_pos (by omega)
  have d : (0:ℝ) < (m-1).choose (s+j) := by exact_mod_cast Nat.choose_pos (by omega)
  have e : (0:ℝ) < m-1-s-j := by
    have h : (s:ℝ)+j+1 < m := by exact_mod_cast hi
    linarith
  have h : ((m-1).choose (s+j+1):ℝ)*((s:ℝ)+j+1) =
      ((m-1).choose (s+j):ℝ)*((m:ℝ)-1-s-j) := by
    have g := congrArg (Nat.cast (R:=ℝ)) (Nat.choose_succ_right_eq (m-1) (s+j))
    rw [Nat.cast_mul,Nat.cast_mul, Nat.cast_sub (by omega : s+j ≤ m-1),
      Nat.cast_sub (by omega : 1 ≤ m)] at g
    push_cast at g
    rw [g]
    ring
  rw [← sub_div]
  field_simp
  linarith only [congrArg (· * (y-z)) h]

universe u
variable {K : Type u} [Field K] [CharZero K] {m s b L : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s b} {i : Fin m} {ε γ : ℝ}

def CommonNode.yes (v : CommonNode I s b) (i : Fin m) (j : ℕ) := nodeYes (v.Y j) i
def CommonNode.no (v : CommonNode I s b) (i : Fin m) (j : ℕ) := nodeNo (v.Y j) i
def CommonNode.t (v : CommonNode I s b) (i : Fin m) (j : ℕ) :=
  dim (v.tower i j)/(m-1).choose (s+j)

theorem activeBand (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε)
    (he : 0 ≤ ε) (hb : 1 ≤ b) (hu : 0 < s) (hi : s+b < m)
    (band : ∀ j : ℕ, j < b → (m:ℝ)/3 ≤ (s:ℝ)+j ∧ (m:ℝ)/3 ≤ (m:ℝ)-s-j-1)
    (active : activeSite v i) :
    ReadBand m s ε b (v.yes i) (v.no i) := by
  refine ⟨by exact_mod_cast (show 0 < m by omega),he,hb,band,?_,?_⟩
  · intro j hj
    have a : ∀ c : Bool, 0 ≤ dim (piece (v.Y (j+1)) i c)/childDim m (s+(j+1)) c -
        dim (piece (v.Y j) i c)/childDim m (s+j) c + ε := by
      intro c
      have d := h.child j hj c _ (piecePure i (v.Y j) c)
      have f := div_le_div_of_nonneg_right (dim_mono (pieceNext (v:=v) (i:=i) g j hj c))
        (by unfold childDim; positivity : 0 ≤ childDim m (s+(j+1)) c)
      linarith
    exact ⟨a true,a false⟩
  · intro j hj
    obtain ⟨x,hx,hn⟩ := active
    let f := (wordProject K (s+j+1) i).comp (I.mul 1 (s+j) x)
    let U := piece (v.Y j) i false
    have a : U.map f ≤ piece (v.Y (j+1)) i true := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
      exact mem_map.mpr ⟨_,v.inc j hj _ hx _ hy.1,rfl⟩
    have d : U ⊓ LinearMap.ker f = ⊥ := by
      apply eq_bot_iff.mpr
      intro y hy
      exact g.strip (s+j) i x hn _ hy.1.2 hy.2
    have e := rankOfMap f U
    rw [d,show dim (⊥ : Space K m (s+j)) = 0 by simp [dim],add_zero] at e
    exact div_le_div_of_nonneg_right (e.symm.trans_le (dim_mono a)) (by positivity)

theorem directionRank (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε)
    (hu : 0 < s) (hi : s+b < m) (active : activeSite v i)
    (j : ℕ) (hj : j < b) :
    nodeV (v.Y 0) i ≤ v.no i (j+1)+v.t i (j+1)-v.no i 0+2*((j:ℝ)+1)*ε+
      ((s:ℝ)+j+1)/(m-1-s-j:ℝ)*(v.yes i (j+1)-v.t i j) := by
  have a := (g.sameDirPow10 v i hu hi active j hj).2
  have d := kernelGrowth g h (j:=j+1) hj
  have e := imageGrowth g h (j:=j+1) hj
  let w := (m-1).choose (s+j+1)
  have g₁ := div_le_div_of_nonneg_right a (by positivity : (0:ℝ) ≤ w)
  have g₂ := chooseNormalize (m:=m) (s:=s) (j:=j) (by omega)
    (dim (piece (v.Y (j+1)) i true)) (dim (v.tower i j))
  unfold CommonNode.yes CommonNode.no CommonNode.t nodeYes nodeNo nodeV at *
  rw [show s+(j+1)-1=s+j by omega, ← g₂]
  unfold w at g₁
  simp only [add_div,sub_div, Nat.cast_add,Nat.cast_one,← Nat.add_assoc] at g₁ d e ⊢
  linarith

theorem buildDirection (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε)
    (hu : 0 < s) (hi : s+b < m) (active : activeSite v i)
    (hl : 1 ≤ L) (within : L+1 ≤ b) (near : |(s:ℝ)/m-1/2| ≤ 1/(50*(L:ℝ)))
    (excess : 0 ≤ γ ∧ γ ≤ 1/(10*(L:ℝ)))
    (ratio : ∀ j : ℕ, j < L → 0 < (m:ℝ)-1-s-j ∧ ((s:ℝ)+j+1)/(m-1-s-j:ℝ) ≤ 1+γ) :
    DirectionData m s ε b L (v.yes i) (v.no i) (nodeV (v.Y 0) i) γ (v.t i) := by
  refine ⟨hl,within,near,excess,rfl,?_,?_,ratio,fun j hj => directionRank g h hu hi active j (by omega)⟩
  · intro j hj
    apply (kernelGrowth g h (j:=j) (by omega)).trans
    exact div_le_div_of_nonneg_right (dim_mono (kernelWithin g (by omega : j ≤ b)).2) (by positivity)
  · intro j hj
    exact div_le_div_of_nonneg_right (g.sameDirPow10 v i hu hi active j (by omega)).1 (by positivity)
