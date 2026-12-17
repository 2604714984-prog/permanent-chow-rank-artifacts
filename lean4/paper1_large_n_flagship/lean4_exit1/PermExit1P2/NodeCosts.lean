module

public import PermExit1P2.DirectionRank

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {m s b L : ℕ}

def normalizedMix (Y : Space K m s) (i : Fin m) :=
  (dim (piece Y i true)+dim (absentImage Y i)-dim Y)/m.choose s

theorem mixFormulas (Y : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    normalizedMix Y i = mixBottom ((s:ℝ)/m) (nodeV Y i) (nodeNo Y i) ∧
    normalizedMix Y i = ((s:ℝ)/m)*(nodeYes Y i-nodeP Y i) ∧
    nodeYes Y i-nodeNo Y i-(nodeV Y i-nodeNo Y i)/((s:ℝ)/m) = nodeP Y i-nodeV Y i := by
  have d := splitWeight m s lo hi 0 (dim (absentImage Y i)-dim (piece Y i false))
  have g := splitWeight m s lo hi (dim (piece Y i true)-dim (purePresent Y i)) 0
  simp only [zero_div,mixMean,mul_zero,zero_add,add_zero,sub_div] at d g
  have a := pieceSplit Y i
  have e := pureRank Y i
  have h := nodeBalance Y i lo hi
  refine ⟨?_,?_,?_⟩
  · unfold normalizedMix mixBottom nodeV nodeNo
    rw [d]
    simp only [add_div,sub_div]
    rw [← a,add_div]
    ring
  · unfold normalizedMix nodeYes nodeP
    rw [g]
    rw [← sub_div,e,← a]
    ring
  · rw [← h]
    have hm : 0 < m := by omega
    field_simp
    ring

theorem projectionFormula (Y : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    projectionPotential Y i = (s:ℝ)/m*(1-s/(m:ℝ))*(nodeYes Y i-nodeNo Y i) := by
  have a := splitWeight m s lo hi (dim (piece Y i true)) (dim (piece Y i false))
  have d := splitWeight m s lo hi (dim (piece Y i true)) 0
  rw [pieceSplit] at a
  simp only [zero_div,mixMean,mul_zero,add_zero] at d
  unfold projectionPotential density nodeYes nodeNo
  rw [← a,← d]
  unfold mixMean
  ring

theorem zeroMixBound (Y : Space K m s) (i : Fin m) (lo : 0 < s) (hi : s < m) :
    |nodeYes Y i-nodeNo Y i| ≤ 1 ∧ -1 ≤ nodeP Y i-nodeV Y i ∧ normalizedMix Y i ≤ 1 := by
  obtain ⟨a,d,f,g,h,j⟩ := nodeRange Y i lo hi
  have hm : 0 < m := by omega
  have ht : (s:ℝ)/m ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hi.le)
  rw [(mixFormulas Y i lo hi).2.1]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by linarith,
    (mul_le_of_le_one_left (sub_nonneg.mpr d) ht).trans (by linarith)⟩

variable [CharZero K] {I : P2BridgeInterface K m} {v : CommonNode I s b}
    {i : Fin m} {ε γ : ℝ}

theorem CommonNode.weight (v : CommonNode I s b) (i : Fin m) (j : ℕ)
    (lo : 0 < s) (hi : s+j < m) :
    localGap m s (v.yes i) (v.no i) j = density (v.Y j) := by
  unfold localGap yes no nodeYes nodeNo density
  rw [← Nat.cast_add,splitWeight _ _ (by omega) hi,pieceSplit]

theorem cumulativeParent (h : ParentAndRepinLoss v i ε) {j : ℕ} (hj : j ≤ b) :
    density (v.Y 0) ≤ density (v.Y j)+j*ε := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    linarith [ih (by omega),h.parent j hj]

open scoped Classical in
def CommonNode.fee (v : CommonNode I s b) (i : Fin m) (ε : ℝ) :=
  density (v.Y b)-density (v.Y 0)+(2*b+4)*ε + if activeSite v i then 0 else 1

theorem nodeCosts (g : P2DirectionInterface I) (v : CommonNode I s b) (i : Fin m)
    (hb : 1 ≤ L ∧ max 3 (L+1) ≤ b) (hu : 1 ≤ s ∧ s+b < m)
    (he : 0 ≤ ε) (step : ParentAndRepinLoss v i ε)
    (band : ∀ j : ℕ, j < b → (m:ℝ)/3 ≤ (s:ℝ)+j ∧ (m:ℝ)/3 ≤ (m:ℝ)-s-j-1)
    (ratios : ∀ j : ℕ, j < L → 0 < (m:ℝ)-1-s-j ∧ ((s:ℝ)+j+1)/(m-1-s-j:ℝ) ≤ 1+γ)
    (near : |(s:ℝ)/m-1/2| ≤ 1/(50*(L:ℝ)) ∧ 0 ≤ γ ∧ γ ≤ 1/(10*(L:ℝ))) :
    let θ := (s:ℝ)/m
    let d := v.yes i 0-v.no i 0
    let db := v.yes i b-v.no i b
    let D := density (v.Y b)-density (v.Y 0)
    let E := v.fee i ε
    max (-d) 0 ≤ 3*E ∧ |db-d| ≤ 8*E ∧
    max (-d) 0+|db-d|+normalizedMix (v.Y 0) i+normalizedMix (v.Y b) i ≤ 80*(max d 0+E) ∧
    mixMean θ (v.yes i b-v.yes i 0) (v.no i b-v.no i 0) = D-b*db/m ∧
    (∀ k ≠ i, mixMean θ (nextPotential (v.Y 0) i k true) (nextPotential (v.Y 0) i k false) ≤
      projectionPotential (v.Y 0) k+projectionPotential (v.Y 0) i/(m-1:ℝ)) ∧
    -(1+3/(L:ℝ))*max d 0-60*E ≤ nodeP (v.Y 0) i-nodeV (v.Y 0) i := by
  classical
  have first : s+0 < m := by omega
  have read : mixMean ((s:ℝ)/m) (v.yes i b-v.yes i 0) (v.no i b-v.no i 0) =
      density (v.Y b)-density (v.Y 0)-b*(v.yes i b-v.no i b)/m := by
    rw [← v.weight i _ hu.1 hu.2,← v.weight i 0 hu.1 first]
    simpa only [localGap,Nat.cast_zero,add_zero] using
      readIdentity m s b (v.yes i 0) (v.no i 0) (v.yes i b) (v.no i b) 0
  have pot := fun k => physicalPotential (v.Y 0) i k hu.1 first
  have e := projectionFormula (v.Y 0) i hu.1 first
  dsimp only
  by_cases h : activeSite v i
  · have r := activeBand g step he (by omega) hu.1 hu.2 band h
    have a := buildDirection g step hu.1 hu.2 h hb.1 (by omega) near.1 near.2 ratios
    have p := pureGrowth g step
    rw [← nodeBalance _ _ hu.1 first] at p
    obtain ⟨z,d,f,q,_⟩ := positiveNodeCosts a r (nodeRange (v.Y 0) i hu.1 first).2.2.2.2.1
      (by exact_mod_cast hu.2.le) p
    have hf : v.fee i ε = errorCap m s ε b (v.yes i) (v.no i) := by
      unfold CommonNode.fee errorCap
      rw [ite_eq_left h,add_zero,v.weight i b hu.1 hu.2,v.weight i 0 hu.1 first]
    rw [hf,(mixFormulas _ _ hu.1 first).1,(mixFormulas _ _ (by omega : 0 < s+b) hu.2).2.1,
      Nat.cast_add, ← (mixFormulas _ _ hu.1 first).2.2]
    exact ⟨z,d,f,read,fun k _ => by rw [e];exact pot k,q⟩
  · have hf : 1 ≤ v.fee i ε := by
      unfold CommonNode.fee
      rw [ite_eq_right h]
      linarith [cumulativeParent step le_rfl,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) he]
    obtain ⟨a,d,f⟩ := zeroMixBound (v.Y 0) i hu.1 first
    obtain ⟨x,_,y⟩ := zeroMixBound (v.Y b) i (by omega) hu.2
    obtain ⟨l,p,q,z⟩ := zeroNodeCosts hf (by exact_mod_cast hb.1 : (0:ℝ) < L) a x d f y
    exact ⟨l,p,q,read,fun k _ => by rw [e];exact pot k,z⟩
