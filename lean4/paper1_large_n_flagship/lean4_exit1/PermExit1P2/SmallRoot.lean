module

public import PermExit1P2.Variance

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

universe u
variable {K : Type u} [Field K] [CharZero K] {n b : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2} {B : StrictMax A}
    {src : P2NumericInterface} {e : EndPlan src} {r : TreeScale n e}

theorem LocalInput.smallError (A : LocalInput I L n2) (small : A.B < power n (-1) 8) : A.B*(n:ℝ)^(-100:ℤ) ≤ 1/n := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have g : A.B ≤ 1 := small.le.trans (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have a : (n:ℝ) ≤ (n:ℝ)^100 :=
    le_self_pow₀ hn (by decide : (100:ℕ) ≠ 0)
  rw [zpow_neg,zpow_ofNat]
  apply (mul_le_mul_of_nonneg_right g (by positivity : 0 ≤ ((n:ℝ)^100)⁻¹)).trans
  rw [one_mul,one_div]
  exact inv_anti₀ (by linarith) a

theorem rootFromFixed (tree : ReadTree A B r.config) (laws : P2SliceInterface A)
    (cap : totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ)) (m : MomentScale src n b) :
    -(b:ℝ)/n ≤ tree.root.gap b := by
  let P := (m.high 3 (Or.inl rfl)).prefix
  let M := ⌊sam*n⌋₊
  have g := tree.common laws ∅ (t:=0) (v:=tree.root) rfl
  have hR : reachable n (prefixLimit n) n A.s :=
    ⟨0,A.s,0,Nat.zero_le _,A.valid.2,le_rfl,rfl,rfl⟩
  obtain ⟨_,hu,adj⟩ := P.adjacent n A.s hR
  have ha : M ≤ n := by
    have h : sam ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) h)
  have he : ∀ j < b, tree.root.level j ≤ tree.root.level (j+1)+1/n := by
    intro j hj
    have hs : tree.root.hits.card ≤ A.s := by simp [ReadTree.root]
    have hh := g.adjacent laws hs j (by
      simp [Cursor.occupation,Cursor.m,ReadTree.root]
      omega)
    let q := adjacentSize n (A.s+j)
    obtain ⟨hq,hM⟩ := adj (A.s+j) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have h₀ : q+1 ≤ M := hM.trans (Nat.div_le_self _ _)
    have hp := (repin L ∅ n M q (by simp) hq h₀ ha).2.2.1
    have h₁ : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have hd : defectMean L ∅ q/q ≤ 1/(n:ℝ) := by
      apply hp.trans
      rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
      exact (cap.trans (A.smallError B.small)).trans (le_mul_of_one_le_right (by positivity) h₁)
    simp only [Cursor.occupation,Cursor.m,ReadTree.root,card_empty,Nat.sub_zero] at hh
    exact hh.trans (add_le_add le_rfl hd)
  have t : ∀ j ≤ b, tree.root.level 0 ≤ tree.root.level j+j/(n:ℝ) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_add,Nat.cast_one,add_div]
      linarith [he j hj,ih (by omega)]
  rw [Cursor.gap,neg_div]
  linarith [t b le_rfl]

/-- 只余 P2.1 中小首到首遇事件的传递。数值输入只用本树指定的计划。 -/
theorem everyTableFromEncounter (r : TreeScale n e) (tree : ReadTree A B r.config)
    (laws : P2SliceInterface A) (encounter : bernOver univ (1/256) (dependentEvent L) ≤ 18*A.B)
    (b : ℕ) (hb : b=3 ∨ b=e.span.L+3)
    (cap₃ : tree.root.shifted 3 ≤ r.threeFine.caps.K/n)
    (cap : b=e.span.L+3 → tree.root.shifted (e.span.L+3) ≤ r.longFine.caps.K/n) :
    CylinderLaw tree ∧ LivePinLaw r L ∧
    (b=3 → TableLaw tree r.threeFine) ∧ (b=e.span.L+3 → TableLaw tree r.longFine) := by
  have a := smallFixedLoss r.raised L ⟨A.headNonneg,B.small.le⟩ encounter
  exact everyTableWithRoots r tree laws b hb
    ⟨rootFromFixed tree laws a r.threeFine,cap₃⟩
    (fun he => ⟨rootFromFixed tree laws a r.longFine,cap he⟩)
