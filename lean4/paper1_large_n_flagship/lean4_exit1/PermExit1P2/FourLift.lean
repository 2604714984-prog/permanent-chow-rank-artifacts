module

public import PermExit1P2.FourBand

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Four
open _root_.Perm86.P2.Lex
universe u
variable {K : Type u} [Field K] [CharZero K] {n m s : ℕ} {I : P2BridgeInterface K m}
    {v : CommonNode I s 3} {i : Fin m} {a ε w ξ C : ℝ} {src : P2NumericInterface}

omit [CharZero K] in
theorem fromDirection {X : Space K m 1} {Y : Space K m s} {Z : Space K m (s+1)}
    (a : ∀ x ∈ X, ∀ y ∈ Y, product x y ∈ Z) (act : ∃ x ∈ X, site x i ≠ 0) :
    liftable i (piece Y i false) (piece Z i true) := by
  obtain ⟨x,hx,hn⟩ := act
  intro y hy
  have e : wordProject K s i y=0 := hy.2
  refine ⟨wordProject K (s+1) i (product x y),mem_map.mpr ⟨_,a x hx y hy.1,rfl⟩,
    site x i,hn,fun V hv => by simp [wordProject,hv],fun W hw => ?_⟩
  have hi : i ∈ (put i W hw).val := mem_insert_self _ _
  change (if i ∈ (put i W hw).val then product x y (put i W hw) else 0) = _
  rw [ite_eq_left hi,product,sum_eq_single_of_mem i hi,dite_eq_left hi,
    show strip (put i W hw) i hi = W from Subtype.ext (erase_insert hw)]
  intro j hj u
  rw [dite_eq_left hj]
  have f := congrFun e (strip (put i W hw) j hj)
  have t : i ∈ (strip (put i W hw) j hj).val := mem_erase.mpr ⟨u.symm,hi⟩
  have z : y (strip (put i W hw) j hj) = 0 := by simpa [wordProject,t] using f
  rw [z,mul_zero]


def coefficients (I : P2BridgeInterface K m) (s : ℕ) :=
  ∀ (x : Layer K m 1) (y : Layer K m s), I.mul 1 s x y = product x y

theorem base (v : CommonNode I s 3) (f : coefficients I s) :
    ∀ x ∈ v.X, ∀ y ∈ v.Y 0, product x y ∈ v.Y 1 := by
  intro x hx y hy
  rw [← f x y]
  exact v.inc 0 (by decide) x hx y hy

theorem fixedMiss (g : P2DirectionInterface I) (f : coefficients I s)
    (p : Room m s a) (he : 0 ≤ ε) (step : ParentAndRepinLoss v i ε)
    (act : activeSite v i) {r : Initial.History m} (hr : r.toFinset=univ) :
    misses r (v.Y 0) (v.Y 1) i ≤ m.choose s*(4*(5*max (difference v i) 0+65*fee v ε)) := by
  have inc := base v f
  have val := rootValid (X:=v.X) (Y:=v.Y 0) (Z:=v.Y 1) (fun x hx _ => inc x hx)
  have a := fromDirection (i:=i) inc act
  have b := active (r:=r) (R:=∅) (P:=∅) a (by intro _ _ _ _;simp)
    (by intro _ _ _ _;simp) (by simp [hr])
  have hi := (window p).hi
  have up : ((m.choose (s+1)):ℝ) ≤ 3*m.choose s := by
    simpa [start,Cursor.m,Cursor.occupation] using nextCap val p (by simp)
  obtain ⟨h,y⟩ := mixGap g (window p) he step act
  have c := (extraBound hr (v.Y 0) i (by omega)).trans
    (mul_le_mul_of_nonneg_right (y 0 (by decide)) (by positivity))
  have d := (extraBound hr (v.Y 1) i (by omega)).trans
    (mul_le_mul_of_nonneg_right (y 1 le_rfl) (by positivity))
  have d' := mul_le_mul_of_nonneg_left up
    (by positivity : 0 ≤ 5*max (difference v i) 0+65*fee v ε)
  simp only [Nat.add_zero] at c
  linarith only [b,c,d,d']

