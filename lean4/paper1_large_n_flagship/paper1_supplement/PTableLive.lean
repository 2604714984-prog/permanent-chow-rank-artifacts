import PermExit1P2.Assembly
import PermExit1P2.TreePlan

/-! The reserve for a fixed degree can be chosen independently of the
later selection parameter L. This file uses the actual live-node test,
including its additional pin, on an arbitrary query tree. -/

noncomputable section
namespace Paper1
open Perm86.P2 Real Finset Filter

universe u
variable {K : Type u} [Field K] {n b k T : ℕ} {ρ : ℝ}

/-- T is the total number of steps, opening included. -/
structure TableReserve (n T b k : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  upper : ρ < 1
  time : 2*T < n
  size : 1 < k
  small : 12*k ≤ n
  lower : ρ*n/4 ≤ (k:ℝ)-1
  room : 8*power n 3 4+24+T+2*b < (k:ℝ)-1
  tail : 1/2 ≤ binEvent (n-T) ρ (k ≤ ·)

theorem tableReserveEventually (op b : ℕ) (hp : 0 < ρ) (hu : ρ < 1/4) :
    ∀ᶠ n : ℕ in atTop, ∃ k, TableReserve n (op + trialLimit n) b k ρ := by
  let r : RaisedRates := ⟨ρ,ρ⟩
  have hr : r.ρ < 1 := by change ρ < 1; linarith
  filter_upwards [reserveReady r hp hr op b] with n hn
  obtain ⟨time,size,lower,room,tail⟩ := hn
  refine ⟨r.reserve n,hp,hr,time,size,?_,lower,?_,tail⟩
  · have hk : (12:ℝ)*r.reserve n ≤ n := by
      change 12*(⌊ρ*n/3⌋₊:ℝ) ≤ n
      linarith only [Nat.floor_le (show 0 ≤ ρ*n/3 by positivity),
        mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) n)]
    exact_mod_cast hk
  · linarith only [room]

namespace TableReserve

theorem step (a : TableReserve n T b k ρ) {s l z : ℕ}
    (hs : window n s) (hl : l ≤ T) (hz : z ≤ l) :
    StepRoom n (n-l) (s-z) b k := by
  have ht := a.time
  have hk := a.small
  have hw := a.room
  obtain ⟨lo,hi⟩ := abs_le.mp hs
  have l₀ : (l:ℝ) ≤ T := by exact_mod_cast hl
  have z₀ : (z:ℝ) ≤ l := by exact_mod_cast hz
  have x : 2*s+2*b+4+l ≤ n+k+2*z := by
    have g : 2*(s:ℝ)+2*b+4+l ≤ (n:ℝ)+k+2*z := by
      linarith only [hi,hw,l₀,Nat.cast_nonneg (α:=ℝ) z]
    exact_mod_cast g
  have y : n+4+2*z ≤ 2*s+k+l := by
    have g : (n:ℝ)+4+2*z ≤ 2*(s:ℝ)+k+l := by
      linarith only [lo,hw,l₀,z₀,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast g
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    exact_mod_cast (show n ≤ (n-l)*2 by omega)
  · intro j hj
    refine ⟨?_,?_,?_⟩
    · rw [div_le_iff₀ (by norm_num : (0:ℝ) < 3)]
      exact_mod_cast (show n-l ≤ (s-z+j)*3 by omega)
    · have hh : 3*((↑(s-z):ℝ)+j+1) ≤ 2*(↑(n-l):ℝ) := by
        exact_mod_cast (show 3*(s-z+j+1) ≤ 2*(n-l) by omega)
      linarith only [hh]
    · intro v h₁ h₂
      unfold adjacentSize
      split <;> omega

/-- At a live node, conditioning on one further site still gives the
small loss required by every child layer. -/
theorem repinned (a : TableReserve n T b k ρ) (L : Parent K n) (R : Flags n)
    (ht : R.card ≤ T) (pass : forcedMean L R ρ ≤ ρ^2/100)
    (q : ℕ) (hq : 0 < q) (ha : q+1 ≤ k) :
    zeroSites L R = ∅ ∧ ∀ i ∉ R, defectMean L (insert i R) q/q ≤ 8/(25*(n:ℝ)) := by
  let U := forcedMean L R ρ
  let m := n-R.card
  have hm : m+R.card = n := Nat.sub_add_cancel (by have := a.time; omega)
  have km : k ≤ m := by have := a.small; have := a.time; omega
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := a.time; omega)
  have hk : (1:ℝ) < k := by exact_mod_cast a.size
  have hp := a.pos
  have hu := a.upper
  have hr : totalMean L R k ≤ 2*U := reserveMean L R ρ hp.le hu.le
    (by omega) ht a.tail
  have nn : 0 ≤ totalMean L R k :=
    div_nonneg (sum_nonneg fun _ _ => nullityNonneg _ _) (by positivity)
  have hU : 0 ≤ U := by linarith only [nn,hr]
  have u : U ≤ ρ^2/100 := pass
  have mn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have bound := mul_le_mul mn hr nn hn.le
  obtain ⟨_,_,_,pin,zero⟩ := repin L R m k q hm hq ha km
  constructor
  · apply card_eq_zero.mp
    by_contra h
    have hpos : (1:ℝ) ≤ (zeroSites L R).card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h₁ := (mul_le_mul_of_nonneg_right hpos (Nat.cast_nonneg _)).trans (zero.trans bound)
    have h₂ : 2*U ≤ ρ/4 := by nlinarith only [hp,hu,u]
    linarith only [a.lower,h₁,mul_le_mul_of_nonneg_left h₂ hn.le]
  · intro i hi
    obtain ⟨_,cmp,last⟩ := repinReady hp hu hk hn a.lower U ⟨hU,u⟩
    apply (pin i hi).trans
    apply le_trans _ (cmp.trans last)
    rw [← div_div, ← div_div]
    apply div_le_div_of_nonneg_right _ (by linarith only [hk])
    rw [div_le_div_iff₀ (by linarith only [hk]) hp]
    linarith only [mul_le_mul_of_nonneg_right bound hp.le,
      mul_le_mul_of_nonneg_right a.lower hU,hU]

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}

theorem band (a : TableReserve n T b k ρ) (hb : 1 ≤ b)
    {v : Cursor K n A.s} (laws : P2SliceInterface A) (hs : CommonSlices A v)
    (time : v.R.card ≤ T) (pass : forcedMean L v.R ρ ≤ ρ^2/100)
    (cfg : TreeConfig n) (i : Fin n) (hi : i ∈ v.free) : v.LiveBand i b := by
  obtain ⟨lo,up,half,room⟩ := a.step A.valid.2 time (card_le_card v.subset)
  change 0 < v.occupation at lo
  change v.occupation+b < v.m at up
  have hv : i ∉ v.R := fun h => mem_compl.mp hi (mem_union_left _ h)
  have hh : i ∉ v.hits := fun h => hv (v.subset h)
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnz : L i ∉ slotSpan L v.R := by
    classical
    intro g
    have he : i ∈ zeroSites L v.R := mem_filter.mpr ⟨mem_compl.mpr hv,g⟩
    rw [(a.repinned L _ time pass 1 (by decide) a.size).1] at he
    exact notMem_empty _ he
  refine ⟨lo,up,half,⟨by exact_mod_cast (show 0 < v.m by omega), by positivity,hb,
    fun j hj => ⟨(room j hj).1,(room j hj).2.1⟩,?_,fun j _ => hs.cross laws i hv hnz j⟩⟩
  intro j hj
  have g : ∀ answer : Bool, let w := v.read i hi answer L cfg
                            0 ≤ w.level (j+1)-w.level j+1/n := by
    intro answer
    let w := v.read i hi answer L cfg
    have wc : CommonSlices A w := fun j => ⟨supportPiece (hs j).1 i answer,
      multiplyPiece laws (hs j).2 i answer⟩
    have wl : w.hits.card ≤ A.s := by
      unfold Cursor.occupation at lo
      cases answer <;> simp [w,Cursor.read,card_insert_of_notMem hh] <;> omega
    have wm : w.m = v.m-1 := by
      simp [w,Cursor.read,Cursor.m,card_insert_of_notMem hv]
      omega
    have wo : v.occupation ≤ w.occupation+1 ∧ w.occupation ≤ v.occupation := by
      cases answer <;> simp [w,Cursor.read,Cursor.occupation,card_insert_of_notMem hh]
      omega
    have ha := wc.adjacent laws wl j (by omega)
    let q := adjacentSize w.m (w.occupation+j)
    have hq : 0 < q ∧ q+1 ≤ k := by
      unfold q
      rw [wm]
      unfold Cursor.occupation at wo ⊢
      exact (room j hj).2.2 _ (by omega) (by omega)
    have hf : defectMean L w.R q/q ≤ 1/(n:ℝ) := by
      apply ((a.repinned L v.R time pass q hq.1 hq.2).2 i hv).trans
      field_simp
      norm_num
    change w.level j ≤ w.level (j+1)+defectMean L w.R q/q at ha
    change 0 ≤ w.level (j+1)-w.level j+1/n
    linarith only [ha,hf]
  have d := g true
  have f := g false
  dsimp only at d f
  rw [(v.childLevels i hi L cfg _ lo).1,(v.childLevels i hi L cfg _ lo).1] at d
  rw [(v.childLevels i hi L cfg _ lo).2,(v.childLevels i hi L cfg _ lo).2] at f
  exact ⟨d,f⟩

theorem valid (a : TableReserve n T b k ρ) (hb : 1 ≤ b)
    (tree : ReadTree A B cfg) (laws : P2SliceInterface A) (p : cfg.rates.ρ = ρ)
    (ξ : Flags n) : (tree.flow ξ).valid b T := by
  intro t ht v hv i ha
  have g := (tree.flow ξ).reachedTime (by simp [ReadTree.flow,ReadTree.root]) hv
  have he : v.decideAction L cfg ξ = .read i := ha
  have hi := v.fresh L cfg ξ (Or.inl he)
  apply a.band hb laws (tree.common laws ξ hv) (by omega) _ cfg i hi
  rw [← p]
  unfold Cursor.decideAction at he
  split at he
  next h => exact h.2
  next => contradiction

end TableReserve
end Paper1
