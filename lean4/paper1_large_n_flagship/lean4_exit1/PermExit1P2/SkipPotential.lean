module

public import PermExit1P2.Cutoff
public import PermExit1P2.NodeCosts

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {s : ℕ}

def Cursor.fraction (v : Cursor K n s) := v.occupation/(v.m:ℝ)
def Cursor.coeff (v : Cursor K n s) := 4*v.fraction*(1-v.fraction)
def Cursor.signedSlot (v : Cursor K n s) (i : Fin n) :=
  dim (piece (v.pieces 0) i true)/v.m.choose v.occupation - v.fraction*v.level 0
def Cursor.bag (v : Cursor K n s) := 4*∑ j ∈ v.skips, v.signedSlot j

theorem Cursor.signIdentity (v : Cursor K n s) (lo : 0 < v.occupation) (hi : v.occupation < v.m)
    (i : Fin n) : 4*v.signedSlot i = v.coeff * v.delta i 0 := by
  have g := splitWeight v.m v.occupation lo hi (dim (piece (v.pieces 0) i true)) 0
  simp only [mixMean,zero_div,mul_zero,add_zero] at g
  unfold signedSlot coeff fraction delta
  rw [← v.weighted i 0 lo hi,← g]
  simp only [localGap,mixMean,present,absent,Nat.cast_zero,add_zero]
  ring

theorem Cursor.signCap (v : Cursor K n s) (lo : 0 < v.occupation) (hi : v.occupation < v.m)
    (i : Fin n) : 4*v.signedSlot i ≤ stake v i := by
  have hm : (0:ℝ)<v.m := by exact_mod_cast lo.trans hi
  have a : 0 ≤ v.fraction := by unfold fraction;positivity
  have b : v.fraction ≤ 1 := (div_le_one hm).mpr (by exact_mod_cast hi.le)
  have d : 0 ≤ v.coeff := mul_nonneg (by positivity) (sub_nonneg.mpr b)
  have e : v.coeff ≤ 1 := by unfold coeff;nlinarith [sq_nonneg (2*v.fraction-1)]
  rw [v.signIdentity lo hi]
  exact (mul_le_mul_of_nonneg_left (le_max_left (v.delta i 0) 0) d).trans
    (mul_le_of_le_one_left (le_max_right _ _) e)

theorem Cursor.signDrift (v : Cursor K n s) (lo : 0 < v.occupation) (hi : v.occupation < v.m)
    (i : Fin n) (hf : i ∈ v.free) (j : Fin n) (cfg : TreeConfig n) (L : Parent K n) :
    mixMean v.fraction ((v.read i hf true L cfg).signedSlot j)
      ((v.read i hf false L cfg).signedSlot j) ≤
      v.signedSlot j+v.signedSlot i/((v.m:ℝ)-1) := by
  have a := splitWeight v.m v.occupation lo hi (dim (piece (piece (v.pieces 0) i true) j true))
    (dim (piece (piece (v.pieces 0) i false) j true))
  have b := a.trans_le (div_le_div_of_nonneg_right
    (projectionSubadd (v.pieces 0) i j) (by positivity))
  have d := skippedPotential (by exact_mod_cast (show 1 < v.m by omega) : (1:ℝ)<v.m)
    (y₁:=v.present i 0) (y₀:=v.absent i 0) b
  have e := v.weighted i 0 lo hi
  simp only [localGap,Nat.cast_zero,add_zero] at e
  rw [e] at d
  have eq : v.occupation/(v.m:ℝ)*(1-v.occupation/(v.m:ℝ))*(v.present i 0-v.absent i 0)
      = v.signedSlot i := by
    have h := v.signIdentity lo hi i
    unfold coeff fraction delta at h
    unfold present absent
    linarith only [h]
  rw [eq] at d
  have hn : i ∉ v.R := fun h => mem_compl.mp hf (mem_union_left _ h)
  have hh : i ∉ v.hits := fun h => hn (v.subset h)
  have hm : ∀ x, (v.read i hf x L cfg).m = v.m-1 := fun x => by
    simp [read,m,card_insert_of_notMem hn,Nat.sub_sub]
  have hu : (v.read i hf true L cfg).occupation = v.occupation-1 := by
    simp [read,occupation,card_insert_of_notMem hh,Nat.sub_sub]
  have hg : (v.read i hf false L cfg).occupation = v.occupation := by simp [read,occupation]
  unfold signedSlot fraction
  rw [(v.childLevels i hf L cfg 0 lo).1,(v.childLevels i hf L cfg 0 lo).2,hm,hm,hu,hg,
    Nat.cast_sub lo,Nat.cast_sub (by omega : 1 ≤ v.m),Nat.cast_one]
  exact d

theorem Cursor.bagDrift (v : Cursor K n s) (i : Fin n) (hf : i ∈ v.free)
    (h : v.LiveBand i 3) (cfg : TreeConfig n) (L : Parent K n) {T : ℕ} (ht : v.skips.card ≤ T) :
    mixMean v.fraction (v.read i hf true L cfg).bag (v.read i hf false L cfg).bag ≤
      v.bag + (4*T/n:ℝ)*stake v i := by
  have hi := h.upper
  have lo := h.lower
  have u : v.occupation < v.m := by omega
  have a := sum_le_sum (s:=v.skips) (fun j _ => v.signDrift lo u i hf j cfg L)
  simp only [mixMean,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at a
  have g : 4 ≤ (v.m:ℝ) := by exact_mod_cast (show 4 ≤ v.m by omega)
  have p : 0 < (v.m:ℝ)-1 := by linarith
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := cfg.horizon;omega)
  have e : (v.skips.card:ℝ)/((v.m:ℝ)-1) ≤ 4*T/n := by
    rw [div_le_div_iff₀ p npos]
    have b : (v.skips.card:ℝ) ≤ T := by exact_mod_cast ht
    linarith only [mul_le_mul_of_nonneg_right b npos.le,
      mul_le_mul_of_nonneg_right (by linarith [h.remaining] : (n:ℝ) ≤ 4*(v.m-1:ℝ))
        (Nat.cast_nonneg (α:=ℝ) T)]
  have z := (mul_le_mul_of_nonneg_left (v.signCap lo u i)
    (by positivity : 0 ≤ (v.skips.card:ℝ)/((v.m:ℝ)-1))).trans
    (mul_le_mul_of_nonneg_right e (show 0 ≤ stake v i from le_max_right _ _))
  unfold bag mixMean
  rw [show (v.read i hf true L cfg).skips = v.skips from rfl,
    show (v.read i hf false L cfg).skips = v.skips from rfl]
  simp only [div_eq_mul_inv] at a z ⊢
  linarith only [a,z]
