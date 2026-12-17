module

public import PermExit1P2.HighDegree

@[expose] public section
noncomputable section
namespace Perm86.P2.Physical
open Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s j : ℕ} {R P : Flags n}

open Initial Real
variable [CharZero K] {b t : ℕ} {c : ℝ} {L : Parent K n} {I : P2BridgeInterface K n}
    {n2 : 2 ≤ n} {A : LocalInput I L n2} {Y : Space K n A.s} {r : History n}
    {v : Cursor K n A.s}

def out {a : ℕ} (v : Cursor K n s) (j : ℕ) (Z : Space K n a) :=
  dim Z / v.m.choose (v.occupation+j)

omit [CharZero K] in
theorem split {a : ℕ} (v : Cursor K n s) (i : Fin n) (hi : i ∉ v.R)
    (lo : 0 < v.occupation) (up : v.occupation+j < v.m) (Z : Space K n a) :
    mixMean (((v.occupation:ℝ)+j)/v.m)
      (out (move v i true) j (piece Z i true)) (out (move v i false) j (piece Z i false)) =
      out v j Z := by
  have hh : i ∉ v.hits := fun g => hi (v.subset g)
  have k (a : Bool) : (move v i a).m = v.m-1 := by
    simp only [Cursor.m,move,card_insert_of_notMem hi];omega
  have u : (move v i true).occupation+j = v.occupation+j-1 := by
    simp only [Cursor.occupation,move,ite_true,card_insert_of_notMem hh]
    unfold Cursor.occupation at lo
    omega
  simp only [out,u,k,show (move v i false).occupation=v.occupation from rfl]
  rw [← Nat.cast_add,splitWeight _ _ (by omega) up,pieceSplit]

def ratio (n j : ℕ) := 6*(j:ℝ)/n
def drift (n d : ℕ) := 22*(d:ℝ)/n

omit [CharZero K] in
theorem coins {m u : ℕ} (hn : 0 < (n:ℝ)) (hm : (n:ℝ)/2 ≤ m) (hu : (m:ℝ)/3 ≤ u)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hi : u+j < m) :
    mixMean (((u:ℝ)+j)/m) x y ≤ (1+ratio n j)*mixMean ((u:ℝ)/m) x y := by
  have mp : (0:ℝ) < m := by linarith
  have r : 0 ≤ ratio n j := by unfold ratio;positivity
  have a : ((u:ℝ)+j)/m ≤ (1+ratio n j)*(u/m) := by
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right mp,add_mul,one_mul,add_le_add_iff_left,
      ratio,div_mul_eq_mul_div,le_div_iff₀ hn]
    nlinarith only [mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ 6*u by linarith)
      (Nat.cast_nonneg (α:=ℝ) j)]
  have b : 1-((u:ℝ)+j)/m ≤ (1+ratio n j)*(1-u/m) := by
    have h : (u:ℝ)/m ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast (show u ≤ m by omega))
    rw [add_mul,one_mul,add_div]
    linarith [mul_nonneg r (sub_nonneg.mpr h),show 0 ≤ (j:ℝ)/m by positivity]
  unfold mixMean
  rw [mul_add (1+ratio n j),← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right a hx) (mul_le_mul_of_nonneg_right b hy)

set_option maxHeartbeats 600000 in
theorem one (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (a : Regular A R v) (ht : R.card < horizon n) (i : Fin n) (hi : i ∉ R)
    (small : 6*(↑(b+d):ℝ) < n)
    (Z : Space K n (A.s+b+d)) (F : Cursor K n A.s → ℝ)
    (hp : ∀ z, 0 ≤ F (move v i z))
    (lower : ∀ z, (move v i z).level b - F (move v i z) ≤ out (move v i z) (b+d) (piece Z i z)) :
    v.level b-((1+ratio n (b+d))*branch i F v+drift n d*fee L b c v i) ≤ out v (b+d) Z := by
  have hn : (0:ℝ) < n := by positivity
  have hv : i ∉ v.R := by rwa [a.1]
  obtain ⟨hm,h⟩ := a.coeffs p w ht.le
  have u := h 0 (by have := p.fixed.1;omega)
  simp only [Nat.cast_zero,add_zero,sub_zero] at u
  have up : v.occupation+(b+d) < v.m := by
    have e : (v.occupation:ℝ)+(b+d:ℕ) < v.m := by linarith
    exact_mod_cast e
  have lo : 0 < v.occupation := by have := (a.range p ht.le).1;omega
  obtain ⟨a₀,a₁⟩ := a.signs p w laws ht i hi
  have z := (a.basics p laws ht.le i).1
  have neg : -v.delta i b ≤ 11*fee L b c v i := by
    linarith [(abs_le.mp a₁).1,le_max_left (-v.delta i 0) 0]
  have mp : (0:ℝ) < v.m := by linarith
  have k : (d:ℝ)/v.m*(-v.delta i b) ≤ drift n d*fee L b c v i := by
    refine (mul_le_mul_of_nonneg_left neg (by positivity : 0 ≤ (d:ℝ)/v.m)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ z
    rw [drift,div_mul_eq_mul_div,div_le_div_iff₀ mp hn]
    nlinarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) d)]
  let q := ((v.occupation:ℝ)+(b+d:ℕ))/v.m
  have q0 : 0 ≤ q := by unfold q;positivity
  have q1 : q ≤ 1 := (div_le_one mp).mpr (by exact_mod_cast up.le)
  have g := add_le_add (mul_le_mul_of_nonneg_left (lower true) q0)
    (mul_le_mul_of_nonneg_left (lower false) (sub_nonneg.mpr q1))
  rw [← split v i hv lo up Z]
  apply le_trans _ g
  have shift : mixMean q ((move v i true).level b) ((move v i false).level b) =
      v.level b + d/(v.m:ℝ)*v.delta i b := by
    rw [(moveLevel v i hv lo b).1,(moveLevel v i hv lo b).2,← v.weighted i b lo (by omega)]
    unfold localGap mixMean q Cursor.delta Cursor.present Cursor.absent
    push_cast
    ring
  have bound := coins hn hm u.1 (hp true) (hp false) up
  change mixMean q _ _ ≤ (1+ratio n (b+d))*branch i F v at bound
  unfold mixMean at shift bound
  linarith only [k,shift,bound]

end Perm86.P2.Physical
