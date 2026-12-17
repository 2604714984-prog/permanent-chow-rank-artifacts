module

public import PermExit1P2.OrderBand

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

open scoped Classical in
def zeroFlag (L : Parent K n) (R : Flags n) (i : Fin n) :=
  if i ∈ zeroSites L R then (1:ℝ) else 0

def fee (L : Parent K n) (b : ℕ) (c : ℝ) (v : Cursor K n s) (i : Fin n) :=
  v.gap b+(2*b+4)*loss L c v.R+zeroFlag L v.R i

theorem Regular.basics (a : Regular A R v) (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (ht : R.card ≤ horizon n) (i : Fin n) :
    0 ≤ fee L b c v i ∧ |v.gap b| ≤ fee L b c v i := by
  have h : 0 ≤ zeroFlag L R i := by unfold zeroFlag;split <;> norm_num
  have t := lossPos L c R
  have u := a.low p laws ht
  rw [fee,a.1]
  exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) t],
    abs_le.mpr ⟨by linarith,by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) t]⟩⟩

theorem Regular.deltaRange (a : Regular A R v) (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (ht : R.card < horizon n) (i : Fin n) (hi : i ∉ R) (j : ℕ) (hj : j ≤ b) :
    -1 ≤ v.delta i j ∧ v.delta i j ≤ 1 := by
  have lo : 0 < v.occupation := by have := (a.range p ht.le).1;omega
  have d : ∀ z, (move v i z).level j ∈ Set.Icc (0:ℝ) 1 := by
    intro z
    have g := a.next laws lo i hi z
    have h := (g.range p (by rw [card_insert_of_notMem hi];omega)).2.1
    exact g.cap j (by omega)
  have f := d true
  have g := d false
  obtain ⟨l,k⟩ := moveLevel v i (show i ∉ v.R by rw [a.1];exact hi) lo j
  rw [l,Set.mem_Icc] at f
  rw [k,Set.mem_Icc] at g
  change -1 ≤ v.present i j-v.absent i j ∧ v.present i j-v.absent i j ≤ 1
  constructor <;> linarith

theorem Regular.signs (a : Regular A R v) (p : PrefixScale n b c) (w : prefixRoom n b c)
    (laws : P2SliceInterface A) (ht : R.card < horizon n) (i : Fin n) (hi : i ∉ R) :
    max (-v.delta i 0) 0 ≤ 3*fee L b c v i ∧
    |v.delta i b - v.delta i 0| ≤ 8*fee L b c v i := by
  classical
  have lo : 0 < v.occupation := by have := (a.range p ht.le).1;omega
  have up : v.occupation+b < v.m := by have := (a.range p ht.le).2.1;omega
  have hv : i ∉ v.R := by rw [a.1];exact hi
  by_cases z : L i ∈ slotSpan L R
  · have he : 1 ≤ fee L b c v i := by
      have f : i ∈ zeroSites L R := mem_filter.mpr ⟨mem_compl.mpr hi,z⟩
      rw [fee,a.1,zeroFlag,ite_eq_left f]
      have h := lossPos L c R
      linarith [a.low p laws ht.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) h]
    have g := a.deltaRange p laws ht i hi 0 (by omega)
    have h := a.deltaRange p laws ht i hi b le_rfl
    exact ⟨max_le (by linarith) (by linarith),abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have hz : i ∉ zeroSites L R := fun q => z (mem_filter.mp q).2
  have q : ReadBand v.m v.occupation (loss L c R) b (v.present i) (v.absent i) :=
    ⟨by exact_mod_cast (show 0<v.m by omega),lossPos _ _ _,by have := p.fixed.1;omega,
     (a.coeffs p w ht.le).2,a.children p laws ht i hi,
     fun j _ => a.2.2.cross laws i hv (by rw [a.1];exact z) j⟩
  have g := q.basic
  dsimp only at g
  rw [v.weighted i b lo up,v.weighted i 0 lo (by omega)] at g
  rw [fee,a.1,zeroFlag,ite_eq_right hz,add_zero]
  exact g.2.2

theorem Regular.singleStep (a : Regular A R v) (p : PrefixScale n b c)
    (w : prefixRoom n b c) (laws : P2SliceInterface A) (ht : R.card < horizon n)
    (i : Fin n) (hi : i ∉ R) :
    branch i (fun u => u.gap b) v ≤ v.gap b + (22*b/n)*fee L b c v i - b/(n:ℝ)*stake v i := by
  have lo : 0 < v.occupation := by have := (a.range p ht.le).1;omega
  have up : v.occupation+b < v.m := by have := (a.range p ht.le).2.1;omega
  have hv : i ∉ v.R := by rw [a.1];exact hi
  obtain ⟨f,g⟩ := a.signs p w laws ht i hi
  have e : branch i (fun u => u.gap b) v = v.gap b-b*v.delta i b/v.m := by
    dsimp only [branch,Cursor.fraction,Cursor.gap]
    rw [(moveLevel v i hv lo b).1,(moveLevel v i hv lo b).2,(moveLevel v i hv lo 0).1,
      (moveLevel v i hv lo 0).2,← v.weighted i b lo up,← v.weighted i 0 lo (by omega)]
    simpa only [localGap,Nat.cast_zero,add_zero,Cursor.absent,Cursor.present,Cursor.delta] using
      readIdentity v.m v.occupation b (v.present i 0) (v.absent i 0) (v.present i b) (v.absent i b) 0
  have y := readDrift (by exact_mod_cast (show 0<n by omega) : (0:ℝ) < n)
    (Nat.cast_nonneg (α:=ℝ) b) (a.coeffs p w ht.le).1
    (by exact_mod_cast Nat.sub_le n v.R.card) (a.basics p laws ht.le i).1 f g rfl
  rw [e]
  unfold stake
  simp only [div_eq_mul_inv] at y ⊢
  linarith only [y]

