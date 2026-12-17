module

public import PermExit1P2.FourEdge

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
namespace Four
open _root_.Perm86.P2.Lex
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

theorem gapTransfer (p : FourScale src n a ξ C) {d : ℝ}
    (h : p.constants.influence ≤ 3*(p.constants.mix*(max d 0+1/n))) :
    p.constants.gap ≤ d := by
  obtain ⟨m,l,_,b⟩ := p.transfer
  have t := p.johnson.2.2.2.1
  have k : 0 < p.constants.mix := by linarith
  simp only [div_eq_mul_inv] at h l
  rcases le_total d 0 with g|g
  · rw [max_eq_right g] at h
    linarith
  rw [max_eq_left g] at h
  exact b.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))

end Four

open Four _root_.Perm86.P2.Lex
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {a ε w ξ C : ℝ} {src : P2NumericInterface}

/-- 在统一选择的费用上，从 P1 换位影响量得到同一实际四层的正差。 -/
theorem part2_3 (jlaw : Johnson src) (g : P2DirectionInterface I) (f : coefficients I s)
    (v : CommonNode I s 3) (law : Neighbor v.X s)
    (nm : n ≤ 2*m) (mn : m ≤ 2*n) (room : Room m s a) (nz : ∀ i, activeSite v i)
    (he : 0 ≤ ε) (he' : ε ≤ 1/(n:ℝ)) (step : ∀ i, ParentAndRepinLoss v i ε)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (avg : avgDefect v.X ⌊a*m⌋₊ ≤ w)
    (gap : density (v.Y 3)-density (v.Y 0) ≤ C/n)
    (mid : ξ ≤ density (v.Y 0) ∧ density (v.Y 0) ≤ 1-ξ)
    (large : FourScale src n a ξ C) (prices : priced large) :
    ∃ i, large.constants.gap ≤ difference v i ∧ 0 < large.constants.gap := by
  have pm := room.numbers.1
  have mpos : 0 < m := by exact_mod_cast pm
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨u,y⟩ := shifted (step ⟨0,mpos⟩) gap he'
  obtain ⟨r,hr,b,i,t⟩ := selectSite large prices jlaw f law nm mn room hw hw' avg u mid
  have h := (Four.window room).hi
  have w := edgePositive room.rate large.args.2.2.2.2
  have e := discrepancy hr (v.Y 0) (v.Y 1) i (Four.window room).lo (by omega)
    (fixedMiss g f room he (step i) (nz i) hr) b (by positivity)
  have cp := Nat.choose_pos (show s ≤ m by omega)
  have d := priceBound (d:=difference v i) large prices pn y
  have k := e.trans (mul_le_mul_of_nonneg_left d (by positivity))
  refine ⟨i,gapTransfer large ?_,large.transfer.2.2.1⟩
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (m:ℝ)*m.choose s)
  simp only [Nat.add_zero] at k
  linarith only [k,t]

