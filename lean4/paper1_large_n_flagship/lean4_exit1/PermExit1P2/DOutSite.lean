module

public import PermExit1P2.DOutNormalize
public import PermExit1P2.DPhysical
public import PermExit1P2.DModelLeaf

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

open Quad Starting

variable {m d : ℕ} {H F : Flags n}

def atomFailure (v : Cursor K n s) (H F : Flags n) :=
  bad v.m v.occupation H.card (power n 2 3) F.card

def atomMix (v : Cursor K n s) (H F : Flags n) :=
  (∑ i ∈ v.Rᶜ \ H, tau (part H (v.pieces 0) (number F)) i) /
    ((v.m-H.card:ℕ)*Nat.choose (v.m-H.card) (v.occupation-F.card):ℝ)

theorem atomPos (v : Cursor K n s) (H F : Flags n) : 0 ≤ atomMix v H F :=
  div_nonneg (sum_nonneg fun _ _ => DMix.tau_nonneg _ _) (by positivity)

theorem patternFailure (v : Cursor K n s) (hs : H ⊆ v.Rᶜ) (lo : H.card ≤ v.occupation)
    (hi : v.occupation+H.card ≤ v.m) :
    (∑ F ∈ H.powerset, pWeight v.m v.occupation H.card F.card * atomFailure v H F) =
      extra v H := by
  have e : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have a := averagePatterns hs lo (atomFailure v H)
  rw [e] at a
  have q := fixedRestrict _ _ hs v.occupation lo (e.symm ▸ hi)
    (bad v.m v.occupation H.card (power n 2 3))
  rw [e] at q
  exact a.trans q

theorem asTall {W : Space K n 2} {γ : ℝ} (h : target W H γ) : Tall.target W H γ := by
  unfold Tall.target
  simp only [show 2-1=1 by decide,pow_one]
  exact h

def windowPrice (n : ℕ) (C D : ℝ) :=
  ∀ m j : ℕ, (n:ℝ)/2 ≤ m → m ≤ n → j+2 ≤ m →
    |(j:ℝ)-(m:ℝ)/2| ≤ 16*power n 3 4 →
    let l := coarseOrder n
    P1.MomentWindow n m j 2 l 16 4 ∧
      ∀ v τ z : ℝ, v ∈ Set.Icc 0 1 → 0 ≤ τ → v-P1.relativeError m j l C v τ ≤ z →
        v-P1.relativeError m j l C (1-v) τ-C*((l:ℝ)/m)^2 ≤ z →
        v ≤ z + 2*C*min v (1-v)/n + D*(logProducts n/n + power n (-1) 4*√(log n)*τ)

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

theorem atomWindow (r : ReturnScale n z) (hs : H ⊆ v.Rᶜ) (hf : F ⊆ H)
    (hn : n ≤ (v.Rᶜ \ H).card+r.quad.T+r.quad.hMax)
    (a : v.hits.card ≤ A.s) (b : H.card ≤ v.occupation)
    (good : stopped v = 0) (ok : atomFailure v H F = 0) :
    |(↑(v.occupation-F.card:ℕ):ℝ)-(↑(v.m-H.card:ℕ):ℝ)/2| ≤ 16*power n 3 4 := by
  have c := (card_le_card hf).trans b
  have e : (v.Rᶜ \ H).card = v.m-H.card := by
    rw [card_sdiff_of_subset hs,card_compl,Fintype.card_fin];rfl
  rw [e] at hn
  have eq := v.remaining
  have g : |(v.hits.card:ℝ)-v.R.card*A.s/(n:ℝ)| < power n 2 3 := by
    unfold stopped bad at good
    split at good <;> [norm_num at good;exact lt_of_not_ge (by assumption)]
  have y : |(F.card:ℝ)-H.card*v.occupation/(v.m:ℝ)| < power n 2 3 := by
    unfold atomFailure bad at ok
    split at ok <;> [norm_num at ok;exact lt_of_not_ge (by assumption)]
  have hp : H.card ≤ v.m := by simpa [Cursor.m,card_compl] using card_le_card hs
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have pm : 0 < (v.m:ℝ) := by
    have s : 2*(r.quad.T+r.quad.hMax) ≤ n := r.quad.size.2.2
    exact_mod_cast (show 0 < v.m by omega)
  have e₁ : |(v.occupation:ℝ)-v.m*A.s/n| ≤ power n 2 3 := by
    have u : (v.m:ℝ)+v.R.card=n := by exact_mod_cast eq
    have h : (v.occupation:ℝ)-v.m*A.s/n = -((v.hits.card:ℝ)-v.R.card*A.s/n) := by
      unfold Cursor.occupation
      rw [Nat.cast_sub a]
      field_simp
      linarith only [congrArg (fun x : ℝ => x*(A.s:ℝ)) u]
    rw [h,abs_neg]
    exact g.le
  have h : |(↑((v.occupation-F.card:ℕ):ℤ):ℝ)-
      (↑(v.m-H.card:ℕ):ℝ)*A.s/n| ≤ 2*power n 2 3 := by
    rw [Int.cast_natCast,Nat.cast_sub c,Nat.cast_sub hp]
    have m : (H.card:ℝ) ≤ v.m := by exact_mod_cast hp
    let d := ((v.m:ℝ)-H.card)/v.m
    have d0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr m) pm.le
    have d1 : d ≤ 1 := (div_le_one pm).mpr (sub_le_self _ (by positivity))
    rw [show (v.occupation:ℝ)-F.card-((v.m:ℝ)-H.card)*A.s/n =
        d*(v.occupation-v.m*A.s/(n:ℝ))-(F.card-H.card*v.occupation/(v.m:ℝ)) by
      unfold d;field_simp;ring]
    apply le_trans (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg d0,two_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) d1).trans e₁) y.le
  simpa only [Int.cast_natCast] using
    (r.normal _ hn (by omega) A.s A.valid.2 _ h).2.2
