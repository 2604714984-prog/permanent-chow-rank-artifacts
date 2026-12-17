module

public import PermExit1P2.DPaid
public import PermExit1P2.DMixBound
public import PermExit1P2.DMixTail
public import PermExit1P2.DMixSum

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
variable {src : P2NumericInterface} {a : HighScale src n b c d}
    {M E y T η : ℝ} {l : ℕ} {H : Flags n}

set_option maxHeartbeats 900000 in
theorem insideWindow (p : Bill.Allows b n d a.constants M E)
    (w : prefixRoom n b c) (reg : Regular A R v) (len : R.card=t) (ht : t ≤ horizon n)
    (cutoff : afterCut n t H.card (Rᶜ \ H).card a.constants.CH) (sub : H ⊆ Rᶜ)
    (ord : 4 < l ∧ log n ≤ (l:ℝ) ∧ (l:ℝ) ≤ M*√n*log n) (good : DMix.bad t v = 0) :
    let D := Tall.size b d a.constants.k
    n ≤ 2*(v.m-H.card) ∧ H.card ≤ v.occupation+b ∧ v.occupation+(b+D)+H.card ≤ v.m ∧
    (n:ℝ)/4 ≤ (v.m:ℝ)-(v.occupation+b:ℕ)-D ∧
    ∀ x ≤ H.card, P1.MomentWindow n (v.m-H.card) (v.occupation+b-x) D l 16 M := by
  intro D
  have eq : (Rᶜ \ H).card = v.m-H.card := by
    rw [card_sdiff_of_subset sub,card_compl,Fintype.card_fin,Cursor.m,reg.1]
  have m : (v.m:ℝ)+(t:ℝ)=n := by
    exact_mod_cast (show v.m+t=n by rw [← len,← reg.1];exact v.remaining)
  have z : v.hits.card ≤ t := (card_le_card v.subset).trans_eq (reg.1 ▸ len)
  have q : (t:ℝ)+H.card+↑(b+D) ≤ (n:ℝ)/128 := (p.2.2.2.2.2.2.2.1 _ _ _ cutoff).1
  have u := (reg.coeffs a.prefix w (len ▸ ht)).2 0 (by have := a.prefix.fixed.1;omega)
  simp only [Nat.cast_zero,add_zero,sub_zero] at u
  have r : (n:ℝ)/2 ≤ ↑(v.m-H.card) := (a.odd.2 _ _ _ cutoff).1.trans_eq (by rw [eq])
  have h : n ≤ 2*(v.m-H.card) := by
    exact_mod_cast (show (n:ℝ) ≤ 2*↑(v.m-H.card) by linarith only [r])
  have hs := Nat.cast_nonneg (α:=ℝ) H.card
  have ds := Nat.cast_nonneg (α:=ℝ) D
  have bs := Nat.cast_nonneg (α:=ℝ) b
  have ts := Nat.cast_nonneg (α:=ℝ) t
  push_cast at q
  have low : H.card ≤ v.occupation+b := by
    exact_mod_cast (show (H.card:ℝ) ≤ v.occupation+(b:ℝ) by linarith)
  refine ⟨h,low,?_,?_,fun x hx => ?_⟩
  · exact_mod_cast (show (v.occupation:ℝ)+(b+D:ℝ)+H.card ≤ v.m by linarith)
  · push_cast;linarith
  have g : |(v.hits.card:ℝ)-t*(A.s:ℝ)/n| ≤ power n 3 4 := by
    unfold DMix.bad at good
    split at good
    · norm_num at good
    exact le_of_not_gt (by assumption)
  have a₀ := p.2.2.1 _ _ _ cutoff A.s A.valid.2 _ z g x hx
  have hj : ((v.occupation+b-x:ℕ):ℝ) = (A.s:ℝ)-v.hits.card+b-x := by
    rw [Nat.cast_sub (hx.trans low),Nat.cast_add,Cursor.occupation,Nat.cast_sub reg.2.1]
  have hd : (v.occupation+b-x)+D ≤ v.m-H.card := by
    have hh := a₀.2.1
    rw [← hj,eq,← Tall.sizeEq] at hh
    exact_mod_cast hh
  refine ⟨r,by have := v.remaining;omega,hd,?_,ord⟩
  rw [hj,← eq]
  exact a₀.2.2

end Perm86.P2.Physical
