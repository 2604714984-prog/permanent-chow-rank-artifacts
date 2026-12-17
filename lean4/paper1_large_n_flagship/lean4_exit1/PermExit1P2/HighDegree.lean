module

public import PermExit1P2.TallChoice

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Initial
open Quad (part mass tau timeEnd tauSum)
variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {η x : ℝ}

def Pieces (I : P2BridgeInterface K n) (W W' : Space K n d)
    (Y : Space K n s) (r : Initial.History n) (H : Flags n) :=
  ∀ f : Fin n → Bool,
    let V := path Y f r
    let Z := path (map₂ (I.mul d s) W Y) f r
    (∑ k ∈ range (timeEnd n), dim (part H V k) = dim V) ∧
    (∑ k ∈ range (timeEnd n), dim (part H Z k) = dim Z) ∧
    (∀ i, ∑ k ∈ range (timeEnd n), tau (part H V k) i ≤ tau V i) ∧
    ∀ k, map₂ (I.mul d s) W' (part H V k) ≤ part H Z k

def Certificate (g : Grading I) (Y : Maximizer A η) (a : HighScale src n b c d)
    (Z : Space K n d) (t : ℕ) (perm : Initial.History n) (H : Flags n) : Prop :=
  let r := (perm.take t).reverse
  let R := r.toFinset
  let U := Rᶜ \ H
  let k := a.constants.k
  let q := stepsJ b d k
  let W := block I b k Z A.X A.J
  let W₀ := block I b k (clean Z R) (clean A.X R) (clean A.J R)
  let W' := retain W₀ U
  let V := Initial.layers A Y.Y b
  power n 19 20 ≤ t ∧ (t:ℝ) < 2*power n 19 20 ∧ perm.Nodup ∧ perm.toFinset = univ ∧
  r ∈ Initial.orders n t ∧ Initial.FourCaps A Y.Y b c t r ∧
  (etaZ:ℝ)*n^d ≤ dim Z ∧ g.conv (g.gr Z) (g.gr A.X) ≤ g.power (g.gr A.J) ((d+1)/2) ∧
  2*((b+1)*d+1)*a.constants.cut+2 < k ∧ size b d k = degreeD b d k ∧
  2*q = size b d k+b ∧ A.s+2*q ≤ n ∧
  g.conv (g.gr W) (g.power (g.gr A.X) b) ≤ g.power (g.gr A.J) q ∧
  density (map₂ (I.mul _ _) W V) ≤
    (1+η)^(q-1)*layerRatio n A.s 2^q/layerRatio n A.s (2*q)*density (A.image Y.Y) ∧
  H ⊆ Rᶜ ∧ (A.B < power n (-1) 8 → c=sam → H=∅) ∧
  Ready a L Z A.X A.J R H U ∧ W₀ ≤ clean W R ∧
  W' = block I b k (retain (clean Z R) U) (retain (clean A.X R) U) (retain (clean A.J R) U) ∧
  Pieces I W W' V r H ∧ target W' U a.constants.γ

end Perm86.P2.Tall

namespace Perm86.P2
open Finset Real Submodule Tall Initial
variable {K : Type u} [Field K] [CharZero K] {n b : ℕ} {L : Parent K n}
    {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {src : P2NumericInterface} {η c x : ℝ}

/- Same maximizer, same prefix, and one projected product for every answer. -/
set_option maxHeartbeats 1000000 in
theorem highDegree14 (Y : Maximizer A η) (fail : ¬Test2 L) (hb : 3 ≤ b) (he : 0 ≤ η)
    (mode : c=1/32 ∨ c=sam ∧ A.B < power n (-1) 8)
    (large : ∀ d, oddDegree d → HighScale src n b c d)
    (fit : ∀ d hd, usable (large d hd)) (sample : SampleScale n x)
    (columns : ColumnLaws I L) (laws : P2SliceInterface A)
    (linear : _root_.Perm86.P2.Lex.matchesRank L A.X) (nested : Quad.Nested L A.J)
    (law : Tall.Product I) (g : Grading I) (odd : g.OddInput src A) :
    ∃ d, ∃ hd : oddDegree d, ∃ Z t perm H, Certificate g Y (large d hd) Z t perm H := by
  have w := (coarseFailure sample L fail).1
  obtain ⟨d,hd,Z,hZ,hz,pow⟩ := odd (large 3 (.inl rfl)).count.2 (by linarith)
  let a := large d hd
  have f := fit d hd
  obtain ⟨_,_,_,_,t,lo,hi,perm,hp,hf,hr,caps⟩ := commonPrefix A laws Y.Y a.prefix f.1 f.2.1
  let r := (perm.take t).reverse
  let R := r.toFinset
  have eq : R.card = t := (ordered r hr).2.2.1
  have ht : t ≤ horizon n := (Nat.lt_ceil.mpr hi).le
  obtain ⟨m,l,e,u⟩ := bound a.prefix
  obtain ⟨H,hs,cost,v⟩ := selectLinear L R (M:=halfSample n c) (by omega)
    (by rw [card_compl,Fintype.card_fin];omega) (fraction f.1 (rate a).1 R) linear
  obtain ⟨hh,sm⟩ := exceptionBound f sample columns fail mode cost caps.1
  let U := Rᶜ \ H
  have time : afterCut n R.card H.card U.card a.constants.CH := by
    refine ⟨by rw [eq];exact hi.le,hh,?_⟩
    have := card_le_card hs
    rw [card_compl,Fintype.card_fin] at this
    unfold U
    rw [card_sdiff_of_subset hs,card_compl,Fintype.card_fin]
    omega
  have positive : 0 < (U.card:ℝ) := lt_of_lt_of_le
    (by have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
        positivity) (a.odd.2 _ _ _ time).1
  have dense : (etaZ:ℝ)*n^d ≤ dim Z := by unfold dim;exact_mod_cast hZ
  have ready : Ready a L Z A.X A.J R H U :=
    ⟨rfl,time,positive,dense,nested,linear,fun S hS => by linarith only [v S hS]⟩
  let k := a.constants.k
  let q := stepsJ b d k
  let W := block I b k Z A.X A.J
  let W₀ := block I b k (clean Z R) (clean A.X R) (clean A.J R)
  have cl : W₀ ≤ clean W R := cleanStack law A.J (cleanStack law Z le_rfl (b+1)) k
  have inc : g.conv (g.gr W) (g.power (g.gr A.X) b) ≤ g.power (g.gr A.J) q := by
    unfold W
    rw [g.grBlock]
    exact (pow b hb k).1
  have de : 2*q=size b d k+b := by rw [sizeEq];exact a.degree
  have pq : 0 < q := by omega
  refine ⟨d,hd,Z,t,perm,H,lo,hi,hp,hf,hr,caps,dense,hz,a.order.2.2,sizeEq _ _ _,de,
    (a.room _ A.valid.2).1,inc,g.upper Y he _ _ _ pq de inc,hs,sm,ready,cl,
    retainBlock law _ _ _ _ _ _,?_,ready.interior law⟩
  exact fun ans => ⟨Quad.mass _ _,Quad.mass _ _,Quad.tauSum _ _,allParts law W W₀ _ ans r cl H⟩
