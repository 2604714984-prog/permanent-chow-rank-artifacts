module

public import PermExit1P2.BagBound

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

def mesh (n : ℕ) := 8*(4*power n (-1) 4+10*(n:ℝ)⁻¹+2*power n (-3) 20)
def shrink (n : ℕ) := power n (-3) 20

theorem meshPositive (n : ℕ) : 0 ≤ mesh n := by unfold mesh power;positivity

theorem meshFactor {s m u T : ℕ} (hs : window n s)
    (hn : 0 < n) (ht : (T:ℝ)/n ≤ 2*shrink n)
    (hm : (n:ℝ)/2 ≤ m) (le : m ≤ n) (diff : n ≤ m+T)
    (hu : u ≤ s) (d : s ≤ u+T)
    (lo : (m:ℝ)/3 ≤ u) (hi : (m:ℝ)/3 ≤ m-u-1) :
    1 ≤ (1+mesh n)*(4*((u:ℝ)/m)*(1-u/(m:ℝ))) := by
  let p := (u:ℝ)/m
  have a : (0:ℝ)<m := by linarith [show (0:ℝ)<n by positivity]
  have b : 1/3 ≤ p := (le_div_iff₀ a).mpr (by linarith)
  have c : p ≤ 2/3 := (div_le_iff₀ a).mpr (by linarith)
  have y : 1/2 ≤ 4*p*(1-p) := by nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c)]
  have e : power n (-1) 4*n = power n 3 4 := by
    rw [power,power,← Real.rpow_add_one (by positivity : (n:ℝ) ≠ 0)]
    norm_num
  have f : 2*shrink n*n ≥ T := (div_le_iff₀ (by positivity : (0:ℝ)<n)).mp ht
  have g : |(u:ℝ)-m/2| ≤ (mesh n/8)*n := by
    obtain ⟨l,r⟩ := abs_le.mp hs
    have h₁ : (n:ℝ) ≤ m+T := by exact_mod_cast diff
    have h₂ : (s:ℝ) ≤ u+T := by exact_mod_cast d
    have h₃ : (m:ℝ) ≤ n := by exact_mod_cast le
    have h₄ : (u:ℝ) ≤ s := by exact_mod_cast hu
    unfold shrink at f
    unfold mesh
    have inv := inv_mul_cancel₀ (by positivity : (n:ℝ) ≠ 0)
    rw [abs_le]
    constructor <;> linarith
  have z : |p-1/2| ≤ mesh n/4 := by
    have i := mul_le_mul_of_nonneg_right hm (meshPositive n)
    obtain ⟨l,r⟩ := abs_le.mp g
    unfold p
    rw [abs_le,le_sub_iff_add_le,le_div_iff₀ a,sub_le_iff_le_add,div_le_iff₀ a]
    constructor <;> linarith
  have w : 1-4*p*(1-p) ≤ 2*|p-1/2| := by
    rcases le_total p (1/2) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      nlinarith
  change 1 ≤ (1+mesh n)*(4*p*(1-p))
  linarith only [mul_le_mul_of_nonneg_left y (meshPositive n),w,z]

variable {s : ℕ}

theorem Cursor.restore (v : Cursor K n s)
    (room : 0 < v.occupation ∧ v.occupation < v.m) (factor : 1 ≤ (1+mesh n)*v.coeff)
    (band : ∀ i ∉ v.R, v.LiveBand i 3) :
    ∑ j ∈ v.skips, stake v j ≤ (1+mesh n)*(v.bag+v.skips.card*(3*v.shifted 3)) := by
  have hm : (0:ℝ)<v.m := by exact_mod_cast room.1.trans room.2
  have a : 0 ≤ v.fraction := by unfold fraction;positivity
  have b : v.fraction ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast room.2.le)
  have p : 0 ≤ v.coeff := mul_nonneg (by positivity) (sub_nonneg.mpr b)
  have q : v.coeff ≤ 1 := by unfold coeff;nlinarith [sq_nonneg (2*v.fraction-1)]
  have h : ∀ j ∈ v.skips, v.coeff*stake v j ≤ 4*v.signedSlot j+3*v.shifted 3 := by
    intro j hj
    have d := (band j (fun u => disjoint_left.mp v.disjoint u hj)).step.basic.2.2.1
    rw [v.weighted j 3 room.1 (band j (fun u => disjoint_left.mp v.disjoint u hj)).upper,
      v.weighted j 0 room.1 room.2] at d
    have e : max (-v.delta j 0) 0 ≤ 3*v.shifted 3 := by
      simpa only [mul_one_div,delta,present,absent,shifted,gap] using d
    rw [v.signIdentity room.1 room.2]
    have g := (mul_le_of_le_one_left (le_max_right (-v.delta j 0) 0) q).trans e
    unfold stake
    rcases le_total (v.delta j 0) 0 with u|u
    · rw [max_eq_right u]
      rw [max_eq_left (by linarith : 0 ≤ -v.delta j 0)] at g
      linarith
    · rw [max_eq_left u]
      exact le_add_of_nonneg_right ((le_max_right _ _).trans e)
  have g := sum_le_sum h
  rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at g
  have u := meshPositive n
  apply le_trans (b:=(1+mesh n)*v.coeff*∑ j ∈ v.skips, stake v j)
    (le_mul_of_one_le_left (sum_nonneg fun j _ => le_max_right _ _) factor)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left g (by positivity)

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

theorem ReadTree.allBands (tree : ReadTree A B r.config) (laws : P2SliceInterface A)
    {ξ : Flags n} (good : Good r L tree.openSites ξ) {t v}
    (hv : (tree.flow ξ).reached t v) (ht : t < r.T) :
    ∀ i ∉ v.R, v.LiveBand i 3 := by
  intro i hi
  let u := {v with skips := ∅,disjoint := disjoint_empty_right _}
  have h : CommonSlices A u := tree.common laws ξ (v:=v) hv
  have time := (tree.timeInfo hv ht).2.1
  have g := Cursor.liveBandOfSlices (r:=r) (b:=3) laws h (by decide) (by omega)
    (show v.R.card ≤ r.T by omega) (tree.goodLive good hv ht.le).2 i (by simp [u,Cursor.free,hi])
  exact ⟨g.lower,g.upper,g.remaining,g.step⟩

theorem shortTime (q : SelectScale n e) {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n)) :
    (↑(q.tree.opening.data.T+t:ℕ):ℝ) ≤ 2*t ∧
    (↑(q.tree.opening.data.T+t:ℕ):ℝ)/n ≤ 2*shrink n := by
  have p : (0:ℝ)<t := by exact_mod_cast (q.interval.1.trans (mem_Ico.mp ht).1 : 1 ≤ t)
  have a := q.subsetCap t ht
  have h := (div_le_iff₀ p).mp a.1
  rw [Nat.cast_add]
  exact ⟨h,(div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans
    (by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left a.2.2.2 (by norm_num))⟩
