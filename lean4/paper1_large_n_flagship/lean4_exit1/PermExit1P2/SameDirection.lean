module

public import PermExit1P2.Geometry

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] [CharZero K] {m s b : ℕ} {I : P2BridgeInterface K m}

structure CommonNode (I : P2BridgeInterface K m) (s b : ℕ) where
  X : Space K m 1
  Y : ∀ j, Space K m (s+j)
  inc : ∀ j < b, ∀ x ∈ X, ∀ y ∈ Y j, I.mul 1 (s+j) x y ∈ Y (j+1)

def noSite (X : Space K m 1) (i : Fin m) := X ⊓ LinearMap.ker (wordProject K 1 i)

def ladder (I : P2BridgeInterface K m) (V : Space K m 1) (Y : Space K m s) :
    ∀ j, Space K m (s+j)
  | 0 => Y
  | j+1 => map₂ (I.mul 1 (s+j)) V (ladder I V Y j)

variable (v : CommonNode I s b) (i : Fin m)
def CommonNode.tower := ladder I (absentImage v.X i) (piece (v.Y 0) i false)
def CommonNode.kernelTower := ladder I (noSite v.X i) (piece (v.Y 0) i false)

def activeSite := ∃ x ∈ v.X, site x i ≠ 0

/-- F1 的逐词乘法与 F3 同向幂的原始秩界。此处未除以层维也未加入任何误差项。 -/
structure P2DirectionInterface (I : P2BridgeInterface K m) : Prop where
  comm : ∀ j i x, wordProject K 1 i x = 0 → ∀ y,
    wordProject K (j+1) i (I.mul 1 j x y) = I.mul 1 j x (wordProject K j i y)
  strip : ∀ j i x, site x i ≠ 0 → ∀ y,
    wordProject K j i y = 0 → wordProject K (j+1) i (I.mul 1 j x y) = 0 → y = 0
  sameDirPow10 : ∀ {s b} (w : CommonNode I s b) (i : Fin m), 0 < s → s+b < m →
    activeSite w i → ∀ j < b,
    dim (w.tower i j) ≤ dim (piece (w.Y (j+1)) i true) ∧
    dim (absentImage (w.Y (j+1)) i)+dim (w.kernelTower i (j+1))+dim (w.tower i j) ≤
      dim (piece (w.Y (j+1)) i false)+dim (w.tower i (j+1))+dim (piece (w.Y (j+1)) i true)

def childDim (m s : ℕ) (a : Bool) : ℝ := (m-1).choose (if a then s-1 else s)
def pureSide (Y : Space K m s) (i : Fin m) (a : Bool) :=
  ∀ y ∈ Y, wordProject K s i y = if a then y else 0

/-- 父和再钉处允许对任意同层子空间使用一次相邻乘法。 -/
structure ParentAndRepinLoss (v : CommonNode I s b) (i : Fin m) (ε : ℝ) : Prop where
  parent : ∀ j < b, density (v.Y j) ≤ density (v.Y (j+1))+ε
  child : ∀ j < b, ∀ a : Bool, ∀ U : Space K m (s+j), pureSide U i a →
    dim U / childDim m (s+j) a ≤
      dim (map₂ (I.mul 1 (s+j)) (noSite v.X i) U) / childDim m (s+(j+1)) a + ε

omit [CharZero K] in
theorem wordIdem (y : Layer K m s) (i : Fin m) :
    wordProject K s i (wordProject K s i y) = wordProject K s i y := by
  funext S
  by_cases h : i ∈ S.val <;> simp [wordProject,h]

omit [CharZero K] in
theorem piecePure (Y : Space K m s) (a : Bool) : pureSide (piece Y i a) i a := by
  intro y hy
  cases a
  · exact (show y ∈ Y ∧ wordProject K s i y = 0 from hy).2
  · obtain ⟨z,_,rfl⟩ := mem_map.mp (show y ∈ Y.map (wordProject K s i) from hy)
    exact wordIdem z i

variable {v i} {ε : ℝ}

theorem pieceNext (g : P2DirectionInterface I) (j : ℕ) (hj : j < b) (a : Bool) :
    map₂ (I.mul 1 (s+j)) (noSite v.X i) (piece (v.Y j) i a) ≤ piece (v.Y (j+1)) i a := by
  refine map₂_le.mpr ?_
  intro x hx y hy
  have e := g.comm (s+j) i x hx.2
  cases a
  · have h : y ∈ v.Y j ∧ wordProject K (s+j) i y = 0 := hy
    exact ⟨v.inc _ hj _ hx.1 _ h.1,LinearMap.mem_ker.mpr (by exact (e y).trans (by rw [h.2,map_zero]))⟩
  · obtain ⟨z,hz,rfl⟩ := mem_map.mp (show y ∈ (v.Y j).map (wordProject K (s+j) i) from hy)
    exact mem_map.mpr ⟨_,v.inc _ hj _ hx.1 _ hz,e z⟩

theorem kernelWithin (g : P2DirectionInterface I) {j : ℕ} (hj : j ≤ b) :
    v.kernelTower i j ≤ piece (v.Y j) i false ∧ v.kernelTower i j ≤ v.tower i j := by
  induction j with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ j ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    exact ⟨(map₂_le_map₂_right a).trans (pieceNext g j hj false),
      map₂_le_map₂ (absentSub v.X i) d⟩

theorem propagate (h : ParentAndRepinLoss v i ε) (a : Bool)
    (Z : ∀ j, Space K m (s+j)) (pure : ∀ j ≤ b, pureSide (Z j) i a)
    (next : ∀ j < b, map₂ (I.mul 1 (s+j)) (noSite v.X i) (Z j) ≤ Z (j+1))
    {j : ℕ} (hj : j ≤ b) :
    dim (Z 0)/childDim m s a-j*ε ≤ dim (Z j)/childDim m (s+j) a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have d := h.child j hj a _ (pure j (by omega))
    have f := div_le_div_of_nonneg_right (dim_mono (next j hj))
      (by unfold childDim; positivity : 0 ≤ childDim m (s+(j+1)) a)
    push_cast
    linarith [ih (by omega)]

theorem kernelGrowth (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε)
    {j : ℕ} (hj : j ≤ b) :
    nodeNo (v.Y 0) i-j*ε ≤ dim (v.kernelTower i j)/(m-1).choose (s+j) := by
  refine propagate h false (v.kernelTower i) ?_ (fun _ _ => le_rfl) hj
  intro k hk y hy
  exact piecePure i (v.Y k) false _ ((kernelWithin (v:=v) (i:=i) g hk).1 hy)

theorem imageGrowth (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε)
    {j : ℕ} (hj : j ≤ b) : nodeV (v.Y 0) i-j*ε ≤ nodeV (v.Y j) i := by
  refine propagate h false (fun k => absentImage (v.Y k) i) ?_ ?_ hj
  · intro k _ y hy
    obtain ⟨z,_,rfl⟩ := mem_map.mp hy
    simp [away,wordIdem]
  · intro k hk
    refine map₂_le.mpr ?_
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    refine mem_map.mpr ⟨_,v.inc _ hk _ hx.1 _ hz,?_⟩
    simp [away]
    exact g.comm _ _ x hx.2 z

theorem pureGrowth (g : P2DirectionInterface I) (h : ParentAndRepinLoss v i ε) :
    nodeP (v.Y 0) i-b*ε ≤ nodeP (v.Y b) i := by
  refine propagate h true (fun k => purePresent (v.Y k) i) ?_ ?_ le_rfl
  · intro k _ y hy
    exact (sub_eq_zero.mp (show y-wordProject K (s+k) i y = 0 from hy.2)).symm
  · intro k hk
    refine map₂_le.mpr ?_
    intro x hx y hy
    refine ⟨v.inc _ hk _ hx.1 _ hy.1,LinearMap.mem_ker.mpr ?_⟩
    have hh := (sub_eq_zero.mp (show y-wordProject K (s+k) i y = 0 from hy.2)).symm
    apply sub_eq_zero.mpr
    exact ((g.comm _ _ x hx.2 y).trans (by rw [hh];rfl)).symm
