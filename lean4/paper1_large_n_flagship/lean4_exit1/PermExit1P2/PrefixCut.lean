module

public import PermExit1P2.PrefixRoom

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

variable {n b m u : ℕ} {c : ℝ}

theorem prefixWide (w : prefixRoom n b c) (hu : c ≤ 1) (L : ℕ) (hl : L ≤ b) :
    Ratio.wide n (prefixLimit n) b L := by
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  have y : (prefixLimit n:ℝ) ≤ 3*power n 19 20 := Nat.floor_le (by positivity)
  have g : (L:ℝ) ≤ b := by exact_mod_cast hl
  apply le_trans _ (w.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu))
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) b] :
    1000*(L:ℝ) ≤ 10000*(b+1:ℝ)) (by linarith) (by positivity) (by positivity)

theorem prefixAdjacent (w : prefixRoom n b c) (hc : 0 < c) (hu : c ≤ 1) (hb : 3 ≤ b)
    (r : reachable n (prefixLimit n) m u) :
    b+2 ≤ u ∧ u+b+2 ≤ m ∧ ∀ v ∈ Icc u (u+b),
      0 < adjacentSize m v ∧ adjacentSize m v + 1 ≤ halfSample n c := by
  obtain ⟨a,d,_⟩ := (Ratio.wideRoom (prefixWide w hu 1 (by omega)) le_rfl r).2.2.2.2.2
  refine ⟨a,by omega,fun v hv => ?_⟩
  obtain ⟨l,s,z,t,y,j,e,f⟩ := r
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  have l₀ : (l:ℝ) ≤ 3*power n 19 20 :=
    (show (l:ℝ) ≤ prefixLimit n by exact_mod_cast t).trans (Nat.floor_le (by positivity))
  have u₁ : (u:ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
  have u₂ : (v:ℝ) ≤ (u:ℝ)+b := by exact_mod_cast (mem_Icc.mp hv).2
  have z₁ : (z:ℝ) ≤ l := by exact_mod_cast j
  have e₁ : (m:ℝ)+l = n := by exact_mod_cast e
  have f₁ : (u:ℝ)+z = s := by exact_mod_cast f
  obtain ⟨r₁,r₂⟩ := abs_le.mp y
  have m₁ := (halfLarge w hc).2.2
  have m₂ := prefixSmall w
  have z₀ := Nat.cast_nonneg (α:=ℝ) z
  have b₀ := Nat.cast_nonneg (α:=ℝ) b
  have x : m+3 ≤ 2*v+halfSample n c := by
    exact_mod_cast (show (m:ℝ)+3 ≤ 2*v+halfSample n c by linarith)
  have x' : 2*v+3 ≤ m+halfSample n c := by
    exact_mod_cast (show 2*(v:ℝ)+3 ≤ m+halfSample n c by linarith)
  unfold adjacentSize
  split <;> omega

theorem prefixCut (w : prefixRoom n b c) (hc : 0 < c) (hu : c ≤ 1)
    (a : ℝ) (ha : a=c ∨ a=c/2) (m : ℕ) (l : n ≤ m+prefixLimit n) :
    let k := ⌊a*m/32⌋₊
    1 ≤ k ∧ k + ⌊a*m/2⌋₊ ≤ ⌊a*m⌋₊ ∧
    8*power n 3 4+24+3*power n 19 20+k+2*b < a*m/4 := by
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have q : 0 ≤ power n 19 20 := by unfold power;positivity
  have y : (prefixLimit n:ℝ) ≤ 3*power n 19 20 := Nat.floor_le (by positivity)
  have g := prefixSmall w
  have b₀ := Nat.cast_nonneg (α:=ℝ) b
  have l' : (n:ℝ) ≤ (m:ℝ)+prefixLimit n := by exact_mod_cast l
  have t : (n:ℝ) ≤ 2*m := by
    linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) n) hu]
  have pa : 0 < a := by rcases ha with h|h <;> linarith
  have z : c*n ≤ 4*(a*m) := by
    rcases ha with h|h <;> rw [h] <;>
      linarith [mul_le_mul_of_nonneg_left t hc.le,show 0 ≤ c*m by positivity]
  have a₁ := Nat.floor_le (by positivity : 0 ≤ a*m/32)
  have a₂ := Nat.floor_le (by positivity : 0 ≤ a*m/2)
  refine ⟨(Nat.le_floor_iff (by positivity : 0 ≤ a*m/32)).mpr ?_,
    (Nat.le_floor_iff (by positivity : 0 ≤ a*m)).mpr ?_,?_⟩
  · push_cast;linarith
  · push_cast;linarith [show 0 ≤ a*m by positivity]
  · linarith

