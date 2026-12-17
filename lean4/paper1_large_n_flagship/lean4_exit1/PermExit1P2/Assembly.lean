module

public import PermExit1P2.Slices
public import PermExit1P2.Cylinder

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

open Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n}

variable {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e}

theorem Cursor.liveBandOfSlices {v : Cursor K n A.s} (laws : P2SliceInterface A)
    (hs : CommonSlices A v) {b} (hb : 1 ≤ b) (hu : b ≤ e.span.L+3)
    (time : v.R.card ≤ r.T) (pass : forcedMean L v.R r.rates.ρ ≤ r.rates.stop)
    (i : Fin n) (hi : i ∈ v.free) : v.LiveBand i b := by
  obtain ⟨lo,up,half,room⟩ := r.stepRoom A.valid.2 time (card_le_card v.subset) hu
  change 0 < v.occupation at lo
  change v.occupation+b < v.m at up
  have hv : i ∉ v.R := fun h => mem_compl.mp hi (mem_union_left _ h)
  have hh : i ∉ v.hits := fun h => hv (v.subset h)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have k := r.reserve.1
  have hnz : L i ∉ slotSpan L v.R := by
    classical
    intro g
    have he : i ∈ zeroSites L v.R := mem_filter.mpr ⟨mem_compl.mpr hv,g⟩
    rw [(liveLoss r L _ time pass 1 (by decide) k).1] at he
    exact notMem_empty _ he
  refine ⟨lo,up,half,⟨by exact_mod_cast (show 0 < v.m by omega), by positivity,hb,
    fun j hj => ⟨(room j hj).1,(room j hj).2.1⟩,?_,fun j _ => hs.cross laws i hv hnz j⟩⟩
  intro j hj
  have g : ∀ a : Bool, let w := v.read i hi a L r.config
                       0 ≤ w.level (j+1)-w.level j+1/n := by
    intro a
    let w := v.read i hi a L r.config
    have wc : CommonSlices A w := fun j => ⟨supportPiece (hs j).1 i a,
      multiplyPiece laws (hs j).2 i a⟩
    have wl : w.hits.card ≤ A.s := by
      unfold occupation at lo
      cases a <;> simp [w,read,card_insert_of_notMem hh] <;> omega
    have wm : w.m = v.m-1 := by simp [w,read,m,card_insert_of_notMem hv];omega
    have wo : v.occupation ≤ w.occupation+1 ∧ w.occupation ≤ v.occupation := by
      cases a <;> simp [w,read,occupation,card_insert_of_notMem hh]; omega
    have ha := wc.adjacent laws wl j (by omega)
    let q := adjacentSize w.m (w.occupation+j)
    have hq : 0 < q ∧ q+1 ≤ r.rates.reserve n := by
      unfold q
      rw [wm]
      unfold occupation at wo ⊢
      exact (room j hj).2.2 _ (by omega) (by omega)
    obtain ⟨_,_,hp,hc⟩ := liveLoss r L v.R time pass q hq.1 hq.2
    have hf : defectMean L w.R q/q ≤ 1/(n:ℝ) := by
      apply ((hp i hv).trans hc).trans
      field_simp
      norm_num
    change w.level j ≤ w.level (j+1)+defectMean L w.R q/q at ha
    change 0 ≤ w.level (j+1)-w.level j+1/n
    linarith
  have d := g true
  have f := g false
  dsimp only at d f
  rw [(v.childLevels i hi L r.config _ lo).1,(v.childLevels i hi L r.config _ lo).1] at d
  rw [(v.childLevels i hi L r.config _ lo).2,(v.childLevels i hi L r.config _ lo).2] at f
  exact ⟨d,f⟩

theorem ReadTree.validFlow (tree : ReadTree A B r.config) (laws : P2SliceInterface A)
    (ξ : Flags n) {b} (hb : 1 ≤ b) (hu : b ≤ e.span.L+3) :
    (tree.flow ξ).valid b r.T := by
  intro t ht v hv i ha
  have g := (tree.flow ξ).reachedTime (by simp [flow,root]) hv
  have he : v.decideAction L r.config ξ = .read i := ha
  have hi := v.fresh L r.config ξ (Or.inl he)
  apply Cursor.liveBandOfSlices laws (tree.common laws ξ hv) hb hu (r:=r) (by omega) _ i hi
  unfold Cursor.decideAction at he
  split at he
  next h => exact h.2
  next => contradiction

theorem allTables (r : TreeScale n e) (tree : ReadTree A B r.config)
    (laws : P2SliceInterface A)
    (start₃ : RootCap (tree.flow ∅) r.threeFine)
    (startLong : RootCap (tree.flow ∅) r.longFine) (ξ : Flags n)
    (t : ℕ) (ht : t ≤ r.T) :
    let w := tree.flow ξ
    (∀ v, w.reached t v → -(3:ℝ)/n ≤ v.gap 3 ∧
      -((e.span.L:ℝ)+3)/n ≤ v.gap (e.span.L+3)) ∧
    fixedMean univ (fun W => |(w.follow W t).gap 3|) A.s ≤
      (2*r.threeFine.caps.K+2*3+4)/n ∧
    fixedMean univ (fun W => |(w.follow W t).gap (e.span.L+3)|) A.s ≤
      (2*r.longFine.caps.K+2*((e.span.L:ℝ)+3)+4)/n ∧
    ∑ i ∈ range t, fixedMean univ (fun W => w.pay (w.follow W i)) A.s ≤ e.base.caps.read := by
  have a := tree.validFlow laws ξ (show 1 ≤ 3 by decide) (by omega)
  have b := tree.validFlow laws ξ (show 1 ≤ e.span.L+3 by omega) le_rfl
  obtain ⟨c,d,g⟩ := sameTreeDiscount r tree ξ a b start₃ startLong t ht
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    have q := b.lower startLong.1 ht v hv
    push_cast at q
    exact ⟨a.lower start₃.1 ht v hv, q⟩
  · exact (tree.answerLaw ξ a t ht (fun v => |v.gap 3|)).trans_le c
  · exact (tree.answerLaw ξ b t ht (fun v => |v.gap (e.span.L+3)|)).trans_le d
  · apply le_trans _ g
    exact sum_le_sum fun i hi => (tree.answerLaw ξ a i
      (le_trans (mem_range.mp hi).le ht) (tree.flow ξ).pay).le
