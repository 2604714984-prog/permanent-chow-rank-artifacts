import PSmall
import PTail
import PermExit1P3.Weighted

/-! Scalar accounting and the equality case. The proof adapts
PermExit1P3.Budget and Weighted to take the estimates in Marked directly.
The original family can have nonempty middle, hard, small and tail parts. -/
noncomputable section
namespace Paper1.Direct
open PermExit1P3 PermExit1P3.Book PermExit1P3.Transport PermExit1P3.Split44 Finset
open scoped Classical

set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 1800
universe u v
variable {ι : Type v} {n : ℕ} {M : Finset ι} {r : Reads ι n} {o : Split44 r M}
  {b : Book n M}

structure Vanishes (t : Transport o b) : Prop where
  tail : r.tail M = ∅
  all : C r M = M
  penalty : t.P₀ = 0
  middle : r.middle M = ∅
  energy : t.E = 0
  astar : t.Astar = 0
  paid : b.Xi (C r M) = b.sigma
  zeroQ : q r b = 0
  small : r.small M = ∅
  hit : b.gap (r.whole M) (primary n) = 0
  high : ∀ i ∈ o.H, t.v i = layer n (primary n)
  low : ∀ i ∈ o.B, t.v i = 0 ∧ t.bh i = 0

structure Conclusion (t : Transport o b) : Prop where
  raw : t.RawHeight
  identity : (G n:ℝ)-M.card = b.Xi (C r M)-b.sigma+b.remaining (C r M)-
    b.T (r.tail M)/d n-b.kappa (C r M) false/d n-b.kappa (C r M) true/d n
  bound : (G n:ℝ)-M.card ≤ t.budget
  strict : t.budget ≤ ((TailCoeff n (center n):ℝ)-1/2)*(r.tail M).card-t.P₀
  nonpositive : t.budget ≤ 0
  lower : G n ≤ M.card
  vanish : M.card = G n → Vanishes t

/-- The two height estimates have separate roles. The relaxed one bounds
the budget and forces q to vanish. The unrelaxed one removes S₀. -/
theorem of_marked (t : Transport o b) (marked : t.Marked) (batches : t.BatchRanks)
    (smallRanks : SmallRanks r b) (tail : b.TailInput (C r M) (r.tail M))
    (margin : HeightMargins n) (pair : b.Pairing) : Conclusion t := by
  have win := margin.cost.boards.window
  have hn := win.n3
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have cuts := t.cutsFromRanks win pair batches
  have raw := t.rawHeight54 margin marked cuts (smallHeight win smallRanks)
  obtain ⟨relaxed,splitQ⟩ := t.relaxHeight54 margin raw
  have cost := b.strictTail55 margin.cost pair tail
  have pos := (t.early53 margin.cost marked cuts).2.2.2.2
  have energy := (mul_nonneg (Real.exp_pos _).le t.nonneg.2.2.2).trans marked.exponential
  have paid := (b.account51 win pair).2.2.2.2
  have id := paid
  rw [b.splitXi pair _ _ tail.complement.1 tail.complement.2] at id
  have inc := (increases r b hn).2.1
  have i₀ := div_nonneg (inc false).2 hd.le
  have i₁ := div_nonneg (inc true).2 hd.le
  have i₂ := div_nonneg (inc true).1 hd.le
  have bound : (G n:ℝ)-M.card ≤ t.budget := by
    have h := relaxed
    rw [splitQ,add_div] at h
    unfold budget
    linarith only [id,h,margin.relaxed _ _ i₁ i₂,mul_nonpos_of_nonpos_of_nonneg margin.neg.le i₂]
  have strict : t.budget ≤ ((TailCoeff n (center n):ℝ)-1/2)*(r.tail M).card-t.P₀ := by
    have factor : 0 ≤ 1-2*power4 n := by linarith [(heightPowers hn).2.1]
    have half : ((r.tail M).card:ℝ)/2 ≤ b.T (r.tail M)/d n :=
      (le_div_iff₀ hd).mpr (by linarith [cost.height])
    unfold budget
    linarith only [cost.bound,half,i₀,mul_nonneg factor i₁]
  have nonpos := strict.trans (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr cost.strict.le) (by positivity)).trans pos))
  refine ⟨raw,by linarith only [id],bound,strict,nonpos,?_,?_⟩
  · exact_mod_cast sub_nonpos.mp (bound.trans nonpos)
  intro len
  have zero := bound.trans strict
  rw [len,sub_self] at zero paid
  have empty : r.tail M = ∅ := by
    by_contra ne
    have k : (0:ℝ) < (r.tail M).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr ne)
    linarith only [zero,pos,mul_neg_of_neg_of_pos (sub_neg.mpr cost.strict) k]
  have full := tail.complement.2
  rw [empty,union_empty] at full
  rw [empty,card_empty,Nat.cast_zero] at zero
  have p0 : t.P₀ = 0 := by linarith only [zero,pos]
  have p := p0
  unfold P₀ at p
  have d₀ := decayStrict hn
  have pen := mul_nonneg d₀.le (Nat.cast_nonneg (α:=ℝ) (r.middle M).card)
  have et : t.E = 0 := by linarith only [p,pen,energy]
  have middle : r.middle M = ∅ := by
    have z := (mul_eq_zero.mp (by linarith only [p,et] :
      (1-decay n)*(r.middle M).card=0)).resolve_left d₀.ne'
    exact card_eq_zero.mp (by exact_mod_cast z)
  have ast : t.Astar = 0 := by
    have m := marked.poly
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [et,div_le_iff₀ (by positivity)] at m
    linarith only [m,t.nonneg.2.2.2]
  have xi := (congrArg b.Xi full).trans (sub_eq_zero.mp paid.symm)
  have qzero : q r b = 0 := by
    have z : b.kappa (C r M) true=0 :=
      sub_eq_zero.mpr (congrArg (fun E => b.k E (endW n true)) full.symm)
    rw [z,add_zero] at splitQ
    rw [xi,p0,← splitQ] at relaxed
    have j : 0 ≤ (-2*power4 n+power5 n)*(q r b/d n) := by linarith only [relaxed]
    by_contra f
    have l := lt_of_le_of_ne (increases r b hn).1 (Ne.symm f)
    exact (mul_neg_of_neg_of_pos margin.neg (div_pos l hd)).not_ge j
  have small : r.small M = ∅ := by
    have e := div_nonneg (add_nonneg (inc false).1 (inc true).1) hd.le
    have y := raw.raw
    rw [xi,p0,qzero,zero_div] at y
    have j : 0 ≤ -heightFloor n*(r.small M).card := by linarith only [y,e]
    by_contra f
    have l : (0:ℝ) < (r.small M).card := by
      exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr f)
    exact (mul_neg_of_neg_of_pos (by linarith [heightHalf hn] : -heightFloor n < 0) l).not_ge j
  have hit : b.gap (r.whole M) (primary n) = 0 := by
    have h := marked.before
    rw [Reads.before,middle,empty_union,ast,qzero,zero_div,add_zero,mul_zero,
      div_le_iff₀ hd,zero_mul] at h
    exact le_antisymm h (sub_nonneg.mpr
      (b.contact _ (filter_subset ..) _ (Tail.primary_bound n)).2)
  have ends := t.endpointsOfZero ast
  exact ⟨empty,full,p0,middle,et,ast,xi,qzero,small,hit,ends.1,ends.2⟩

open PermExit1 Perm86.Merge.W
variable {K : Type u} [Field K] [CharZero K] [Fintype ι]
  {L : ι → Parent K n} {w : ι → K} {h : 2 ≤ n}

/-- Physical inputs. The identities, small-group estimates and tail
switch all use the same original table and scalar ledger. -/
theorem physical (margin : HeightMargins n) (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0)
    {o : Split44 (reads L h) univ} (t : Transport o (ledger L h univ))
    (marked : t.Marked) (batches : t.BatchRanks) : Conclusion t := by
  have hn := margin.cost.boards.window.n3
  have split := (pieces (reads L h) univ hn).2.2.2
  exact of_marked t marked batches (small_ranks L h univ)
    (Tail.input hn ht split (fun _ hi => (mem_filter.mp hi).2)) margin (Tail.pairing h ht nw)

end Paper1.Direct
