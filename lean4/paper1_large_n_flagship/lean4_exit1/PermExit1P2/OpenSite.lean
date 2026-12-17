module

public import PermExit1P2.LocalLoss
public import PermExit1P2.OpenReserve

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {v : Cursor K n A.s} {y x : ℝ}

theorem atNode (e : Labels v.R v.m) (h : v.hits.card ≤ A.s) (hs : CommonSlices A v)
    (J : P2BridgeInterface K v.m) (f : ∀ j, Tiny.coefficients I j) (g : ∀ j, Tiny.coefficients J j)
    (b : ℕ) :
    let W := e.node h hs J f g b
    (∀ j, density (W.Y j) = v.level j) ∧
      ∀ i, nodeYes (W.Y 0) i-nodeNo (W.Y 0) i = v.delta (e.f i) 0 := by
  constructor
  · intro j
    unfold density Cursor.level
    exact congrArg (· / (v.m.choose (v.occupation+j):ℝ)) (e.dimRead v.subset _ (hs j).1)
  intro i
  simp only [Labels.node,nodeYes,nodeNo,Cursor.delta,e.piecesRead _ _ (hs 0).1]

theorem siteAt (p : FourScale src n (sam/2) x y) (u : Four.applied.{u} p)
    (e : Labels v.R v.m) (h : v.hits.card ≤ A.s) (hs : CommonSlices A v)
    (J : P2BridgeInterface K v.m) (f : ∀ j, Tiny.coefficients I j) (g : ∀ j, Tiny.coefficients J j)
    (d : P2DirectionInterface J) (l : ∀ j, Neighbor (e.linear A.X) j)
    (nm : n ≤ 2*v.m) (mn : v.m ≤ 2*n) (z : |(v.occupation:ℝ)-v.m/2| ≤ sam/2*v.m/32)
    (w : avgDefect (e.linear A.X) ⌊sam/2*v.m⌋₊ ≤ sam^2/1024)
    (k : v.gap 3 ≤ y/n) (t : x ≤ v.level 0 ∧ v.level 0 ≤ 1-x) :
    ∃ i ∉ v.R, p.constants.gap ≤ v.delta i 0 := by
  let W := e.node h hs J f g 3
  obtain ⟨room,lo,hi,adj⟩ := space p nm mn z
  obtain ⟨M,a⟩ := represent W.X
  obtain ⟨b,c⟩ := thin (M:=M) room nm (by omega) (by rw [a.total];exact w)
  have loss : ∀ i, ParentAndRepinLoss W i (1/(n:ℝ)) := by
    intro i
    apply localLoss g l lo hi
    intro m t hm ht ht' R hr
    obtain ⟨l₁,l₂⟩ := adj m t hm ht ht'
    have hq := reservePin M room (R:=∅) (d:=0) (by simp) l₁ l₂
    dsimp only
    rw [← repinPrice a]
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact hq.1.trans (b.trans c)
    exact (hq.2.1 i (by simp)).trans (b.trans c)
  obtain ⟨h₁,h₂⟩ := atNode e h hs J f g 3
  obtain ⟨i,q,_⟩ := u.2 K v.m v.occupation J d (g _) W (l _) nm mn room
    (visible a room b) _ (by positivity) le_rfl loss (sam^2/1024) (by positivity)
    (by nlinarith [samQuarter,samHalfRange.1]) w (by unfold W;rw [h₁,h₁];exact k)
    (by unfold W;rw [h₁];exact t)
  exact ⟨_,e.fresh i,q.trans_eq (h₂ i)⟩
