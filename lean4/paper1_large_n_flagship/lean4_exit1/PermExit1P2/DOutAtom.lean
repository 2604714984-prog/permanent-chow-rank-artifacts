module

public import PermExit1P2.DOutSite

@[expose] public section
noncomputable section
namespace Perm86.P2.Ending
open Real Finset Module Submodule
open scoped Classical

universe u
variable {K : Type u} [Field K] {n s : ℕ} {L : Parent K n} {src : P2NumericInterface}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {z : EndPlan src} {r : ReturnScale n z}
    {η : Flags n} {t : ℕ} {tree : ReadTree A B r.quad.sel.tree.config}
    {v : Cursor K n A.s}

open Quad Starting
variable {H F : Flags n} {Z : Space K n (A.s+2)} {D : ℝ}

def alphaMix (n : ℕ) := power n (-1) 4 * √(log n)

def traceCost (C D : ℝ) (v : Cursor K n s) (H F : Flags n) :=
  2*C*min (inD v H F) (1-inD v H F)/n + D*(logProducts n/n+alphaMix n*atomMix v H F)

omit [CharZero K] in
theorem traceCostPos {C : ℝ} (hc : 0 < C) (hd : 0 < D) (v : Cursor K n s) (H F : Flags n)
    (h : inD v H F ∈ Set.Icc (0:ℝ) 1) :
    0 ≤ traceCost C D v H F := by
  have m := le_min h.1 (sub_nonneg.mpr h.2)
  have a := atomPos v H F
  have k : 0 ≤ log n := by
    cases n with
    | zero => simp
    | succ n => exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  unfold traceCost alphaMix logProducts power
  positivity

theorem productSquare (law : SquareProduct I) (W : Space K n 2) (V : Space K n s) :
    Transport.product W V = map₂ (I.mul 2 s) W V := by
  have h : I.mul 2 s = Transport.convolution K n 2 s :=
    LinearMap.ext fun x => LinearMap.ext fun y => funext (law s x y)
  rw [h]
  rfl

set_option maxHeartbeats 850000 in
theorem atomBound (price : src.tracePair = Physical.price)
    (laws : P2SliceInterface A) (sq : SquareProduct I)
    (h : joint tree η t v Z) (ht : t ≤ r.quad.T)
    (a : Leaf (a:=r.quad) tree η t v H) (hf : F ⊆ H)
    (hd : 0 < D) (cp : windowPrice n z.quadratic.trace D) :
    inD v H F ≤ outD v H F Z+traceCost z.quadratic.trace D v H F+
      (stopped v+atomFailure v H F) := by
  have hv := jointReached h
  have p := (tree.common laws η hv 0).1
  obtain ⟨u,g⟩ := room hv ht
  obtain ⟨lo,hi,_⟩ := r.quad.room _ _ u
  change r.quad.hMax+2 ≤ v.occupation at lo
  change r.quad.hMax+2+v.occupation ≤ v.m at hi
  obtain ⟨hs,_,hc,hn,small,_,target,lift⟩ := a
  have band := inBand p hs hf (by omega)
  have zero : 0 ≤ outD v H F Z := by unfold outD dim;positivity
  have pos := traceCostPos z.trace.2.2 hd v H F band
  have b : 0 ≤ stopped v := by unfold stopped bad;split <;> norm_num
  have f : 0 ≤ atomFailure v H F := by unfold atomFailure bad;split <;> norm_num
  by_cases stop : stopped v = 0
  case neg =>
    have one : stopped v = 1 := by unfold stopped bad at *;split <;> grind
    linarith only [band.2,zero,pos,f,one]
  by_cases fail : atomFailure v H F = 0
  case neg =>
    have one : atomFailure v H F = 1 := by unfold atomFailure bad at *;split <;> grind
    linarith only [band.2,zero,pos,b,one]
  let j := v.occupation-F.card
  let m := v.m-H.card
  have hc' : (v.Rᶜ \ H).card = m := by
    rw [card_sdiff_of_subset hs,card_compl,Fintype.card_fin];rfl
  rw [hc'] at small
  have wit := atomWindow r hs hf hn g (by omega) stop fail
  have hm : (n:ℝ)/2 ≤ m := (div_le_iff₀ (by norm_num)).mpr (by
    exact_mod_cast (show n ≤ m*2 by omega))
  have hu : m ≤ n := hc'.symm.le.trans (by simpa using card_le_univ (v.Rᶜ \ H))
  obtain ⟨window,bound⟩ := cp m j hm hu (by unfold m j;omega) wit
  have he : (v.R ∪ H)ᶜ = v.Rᶜ \ H := by ext;simp
  have hw := asTall target
  have hz := (lift.2.2.2.2 Z h).2 (number F)
  rw [← productSquare sq] at hz
  rw [← he] at hw hz
  have he' : Physical.pair 2 z.quadratic.γ 16 4 = src.tracePair 2 (z.quadratic.γ/2) 16 4 := by
    rw [price,Physical.pair,Nat.cast_ofNat]
  have avail : (Physical.pair 2 z.quadratic.γ 16 4).2 ≤ n := by
    rw [he']
    exact r.fixed.1
  have sub : v.hits ∪ F ⊆ v.R ∪ H := union_subset_union v.subset hf
  have eq : (v.hits ∪ F).card+j=A.s+0 := by
    rw [(pinCard hs hf).2]
    have := card_le_card hf
    unfold j Cursor.occupation
    unfold Cursor.occupation at lo
    omega
  have a := Physical.pieceBound (he.symm ▸ hc' : (v.R ∪ H)ᶜ.card=m) sub eq (supportPart p H F)
    hw hz (by decide) ⟨z.interior.2.2.1,by norm_num,by norm_num⟩ avail window
  dsimp only at a
  rw [he,he',← z.trace.1] at a
  rw [stop,fail,add_zero,add_zero,traceCost,← add_assoc]
  exact bound _ _ _ band (atomPos v H F) a.1 a.2
