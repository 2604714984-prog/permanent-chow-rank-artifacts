module

public import PermExit1P2.DWindow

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

variable {g : Tall.Grading I} {B : Maximizer A η} {Z : Space K n d}

set_option maxHeartbeats 1500000 in
theorem paidBy (h : Tall.Certificate g B a Z t r H)
    (plan : Bill.Allows b n d a.constants M E) (w : prefixRoom n b c)
    (cols : ColumnLaws I L) (laws : P2SliceInterface A)
    (alg : Starting.Rings K) (f : ∀ j, Tiny.coefficients I j) (prod : Tall.Product I)
    (hy : density B.Y ≤ y) (py : 0 < y)
    (ord : 4 < l ∧ log n ≤ (l:ℝ) ∧ (l:ℝ) ≤ M*√n*log n)
    (tail : answers A B.Y (r.take t).reverse (DMix.bad t) ≤ T) :
    Paid b n d a.constants M l y (pot A B.Y b c 0) (Link.deficit A B.Y a Z) H.card T := by
  let D := Tall.size b d a.constants.k
  intro R hR est
  obtain ⟨_,tt,_,_,hr,caps,_,_,_,_,_,_,_,_,sub,_,ready,_,_,parts,target⟩ := h
  let u := (r.take t).reverse
  let W := Tall.block I b a.constants.k Z A.X A.J
  let O := map₂ (I.mul D (A.s+b)) W (layers A B.Y b)
  have ht : t ≤ horizon n := (Nat.lt_ceil.mpr tt).le
  have len : u.toFinset.card=t := (ordered u hr).2.2.1
  have cut := ready.time
  rw [len] at cut
  obtain ⟨_,h₁,h₂⟩ := plan.2.2.2.2.2.2.2.1 _ _ _ cut
  have hd : 1 ≤ D := by unfold D;rw [Tall.sizeEq,degreeD];omega
  have q := DMix.summed a.prefix w cols laws alg f B.Y O hr ht caps plan.2.2.2.1 h₁ h₂ l y
    (4*D*H.card/(n:ℝ)) R hy (by positivity) hR
  have lower : ∀ v, Regular A u.toFinset v → ∀ ans, v.pieces b = Tall.path (layers A B.Y b) ans u →
      DMix.bad t v = 0 →
      v.level b-(R*Bill.fee n l y (v.level b) (2*DMix.localMix b v)+4*D*H.card/(n:ℝ)) ≤
        out v (b+D) (Tall.path O ans u) := by
    intro v reg ans e ok
    obtain ⟨hm,lo,hi,room,win⟩ := insideWindow (a:=a) plan w reg len ht cut sub ord ok
    have vi : v.R = u.toFinset := reg.1
    have ti := target
    change Tall.target _ (u.toFinsetᶜ \ H) a.constants.γ at ti
    rw [← vi] at ti
    refine DMix.patternBound v n2 hm (by rw [vi];exact sub) reg.2.1 (reg.2.2 b).1
      lo hi room ti ?_ hd ⟨a.margin.1,plan.1⟩ plan.2.1 win hR py est
    intro k
    rw [e,← Transport.productEq prod,vi]
    exact (parts ans).2.2.2 k
  obtain ⟨v,τ,hv,hτ,cost⟩ := q lower
  exact ⟨v,τ,hv,hτ,cost.trans (by gcongr)⟩

end Perm86.P2.Physical
