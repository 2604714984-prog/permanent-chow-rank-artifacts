module

public import PermExit1P3.Assembly

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Book Split44
open scoped Classical
namespace Transport
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M} (t : Transport ord w)

def budget := w.remaining (C r M)-t.P₀-w.T (r.tail M)/d n-
  w.kappa (C r M) false/d n-(1-2*power4 n)*(w.kappa (C r M) true/d n)

structure Data where
  margin : HeightMargins n
  pair : w.Pairing
  major : t.Projection
  batches : t.BatchRanks
  smallRanks : SmallRanks r w
  tail : w.TailInput (C r M) (r.tail M)

theorem Data.cuts (a : t.Data) : t.CutInput :=
  t.cutsFromRanks a.margin.cost.boards.window a.pair a.batches

theorem Data.narrow (a : t.Data) : NarrowInput r w :=
  smallHeight a.margin.cost.boards.window a.smallRanks

variable (a : t.Data)
include a

theorem rawData : t.RawHeight :=
  t.rawHeight54 a.margin (t.mark24 a.margin.cost.boards a.major) a.cuts a.narrow

theorem positiveData : 0 ≤ t.P₀ ∧ 0 ≤ t.E := by
  have m := t.mark24 a.margin.cost.boards a.major
  exact ⟨(t.early53 a.margin.cost m a.cuts).2.2.2.2,
    (mul_nonneg (Real.exp_pos _).le t.nonneg.2.2.2).trans m.exponential⟩

theorem budgetM8 :
    (G n:ℝ)-M.card = w.Xi (C r M)-w.sigma+w.remaining (C r M)-
      w.T (r.tail M)/d n-w.kappa (C r M) false/d n-w.kappa (C r M) true/d n ∧
    (G n:ℝ)-M.card ≤ t.budget ∧
    t.budget = w.remaining (C r M)-t.P₀-w.T (r.tail M)/d n-
      w.kappa (C r M) false/d n-(1-2*power4 n)*(w.kappa (C r M) true/d n) := by
  have h := a.margin
  have win := h.cost.boards.window
  have s := a.tail.complement
  have e := (w.account51 win a.pair).2.2.2.2
  rw [w.splitXi a.pair _ _ s.1 s.2] at e
  have inc := (increases r w win.n3).2.1 true
  have hd : 0 ≤ d n := by unfold d; positivity
  have m := h.relaxed _ _ (div_nonneg inc.2 hd) (div_nonneg inc.1 hd)
  have k := mul_nonpos_of_nonpos_of_nonneg h.neg.le (div_nonneg inc.1 hd)
  obtain ⟨y,x⟩ := t.relaxHeight54 h (t.rawData a)
  rw [x,add_div] at y
  refine ⟨by linarith,?_,rfl⟩
  unfold budget
  linarith

theorem budgetBound :
    t.budget ≤ ((TailCoeff n (center n):ℝ)-1/2)*(r.tail M).card-t.P₀ := by
  have c := a.margin.cost
  have win := c.boards.window
  have s := w.strictTail55 c a.pair a.tail
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  have inc := (increases r w win.n3).2.1
  have kr := div_nonneg (inc false).2 hd.le
  have factor : 0 ≤ 1-2*power4 n := by linarith [(heightPowers win.n3).2.1]
  have kh := mul_nonneg factor (div_nonneg (inc true).2 hd.le)
  have b : ((r.tail M).card:ℝ)/2 ≤ w.T (r.tail M)/d n := (le_div_iff₀ hd).mpr (by linarith [s.height])
  unfold budget
  linarith [s.bound]

theorem nonpositive : t.budget ≤ 0 := by
  have s := w.strictTail55 a.margin.cost a.pair a.tail
  exact (t.budgetBound a).trans (sub_nonpos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr s.strict.le) (by positivity)).trans
      (t.positiveData a).1))

theorem lengthBound : G n ≤ M.card := by
  have h := sub_nonpos.mp ((t.budgetM8 a).2.1.trans (t.nonpositive a))
  exact_mod_cast h

theorem tailEmptyW (len : M.card = G n) :
    r.tail M = ∅ ∧ C r M=M ∧ t.P₀=0 ∧ r.middle M=∅ ∧
    t.E=0 ∧ t.Astar=0 ∧ w.Xi (C r M)=w.sigma := by
  have c := a.margin.cost
  have win := c.boards.window
  have s := w.strictTail55 c a.pair a.tail
  have h := (t.budgetM8 a).2.1.trans (t.budgetBound a)
  rw [len,sub_self] at h
  obtain ⟨p,e⟩ := t.positiveData a
  have empty : r.tail M=∅ := by
    by_contra f
    have l : (0:ℝ) < (r.tail M).card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr f)
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr s.strict) l]
  have full := a.tail.complement.2
  rw [empty,union_empty] at full
  rw [empty,card_empty,Nat.cast_zero] at h
  have p0 : t.P₀=0 := by linarith
  have k := p0
  unfold P₀ at k
  have d0 := decayStrict win.n3
  have u := mul_nonneg d0.le (Nat.cast_nonneg (α:=ℝ) (r.middle M).card)
  have et : t.E=0 := by linarith
  have x : r.middle M=∅ := by
    have q0 := (mul_eq_zero.mp (by linarith : (1-decay n)*(r.middle M).card=0)).resolve_left d0.ne'
    exact card_eq_zero.mp (by exact_mod_cast q0)
  have m := (t.mark24 c.boards a.major).poly
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) win.n3)
  have ast : t.Astar=0 := by
    rw [et,div_le_iff₀ (by positivity)] at m
    linarith [t.nonneg.2.2.2]
  have id := (w.account51 win a.pair).2.2.2.2
  rw [len,sub_self] at id
  exact ⟨empty,full,p0,x,et,ast,(congrArg w.Xi full).trans (sub_eq_zero.mp id.symm)⟩

theorem zeroQW (len : M.card=G n) :
    q r w=increment r w true ∧ 0 ≤ (-2*power4 n+power5 n)*(q r w/d n) ∧ q r w=0 := by
  have h := a.margin
  have win := h.cost.boards.window
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  obtain ⟨_,full,p,_,_,_,eq⟩ := t.tailEmptyW a len
  have splitQ := (increases r w win.n3).2.2
  have zero : w.kappa (C r M) true=0 :=
    sub_eq_zero.mpr (congrArg (fun E => w.k E (endW n true)) full.symm)
  rw [zero,add_zero] at splitQ
  have b := (t.relaxHeight54 h (t.rawData a)).1
  rw [eq,p,← splitQ] at b
  have j : 0 ≤ (-2*power4 n+power5 n)*(q r w/d n) := by linarith
  refine ⟨splitQ,j,?_⟩
  by_contra f
  have l := lt_of_le_of_ne (increases r w win.n3).1 (Ne.symm f)
  exact (mul_neg_of_neg_of_pos h.neg (div_pos l hd)).not_ge j

theorem emptySmallW (len : M.card=G n) :
    0 ≤ -heightFloor n*(r.small M).card ∧ r.small M=∅ := by
  have hn := a.margin.cost.boards.window.n3
  have hd : 0 ≤ d n := by unfold d; positivity
  have i := (increases r w hn).2.1
  have e := div_nonneg (add_nonneg (i false).1 (i true).1) hd
  obtain ⟨_,_,p,_,_,_,eq⟩ := t.tailEmptyW a len
  have b := (t.rawData a).raw
  rw [eq,p,(t.zeroQW a len).2.2,zero_div] at b
  have j : 0 ≤ -heightFloor n*(r.small M).card := by linarith
  refine ⟨j,?_⟩
  by_contra f
  have l : (0:ℝ) < (r.small M).card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr f)
  exact (mul_neg_of_neg_of_pos (by linarith [heightHalf hn] : -heightFloor n < 0) l).not_ge j

end Transport
end PermExit1P3
