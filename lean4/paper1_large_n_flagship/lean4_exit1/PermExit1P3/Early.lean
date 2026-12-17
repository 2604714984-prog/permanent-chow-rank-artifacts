module

public import PermExit1P3.Transition

@[expose] public section
noncomputable section
namespace PermExit1P3

open Real Finset Book Split44
open scoped Classical
namespace Transport
variable {ι : Type*} {n : ℕ} {M : Finset ι} {r : Reads ι n} {ord : Split44 r M}
  {w : Book n M} (t : Transport ord w)

def endCost (E : Finset ι) (w : Book n M) :=
  (w.k E (n/2) + w.k E (endW n true) + w.T E)/d n

def cutCost (E : Finset ι) (w : Book n M) :=
  (∑ a : Bool, let i := align (cut n) (endW n a)
    w.k E i/layer n i) +
  (∑ a : Bool, ∑ j ∈ sources (endW n a),
    if align (cut n) (endW n a) ≤ j then w.c E j/layer n j else 0) +
  beta n (align (cut n))*w.z E (primary n)/d n

structure CutInput : Prop where
  earlyLate : w.Xi (r.before M) ≤ -endCost (r.middle M) w + cutCost (r.middle M) w +
    beta n (align (cut n))*(w.gap (r.before M) (primary n)/d n)
  outside : w.Xi (A₁ r M)-w.Xi (r.before M) ≤ -t.E +
    beta n (headAt n)*(w.gap (r.before M) (primary n)/d n)
  central : -endCost (r.middle M) w-w.sigma ≤ -(↑(r.middle M).card:ℝ) +
    w.c (r.middle M) (n/2)/d n
  widths : cutCost (r.middle M) w+w.c (r.middle M) (n/2)/d n ≤
    (r.middle M).card * (((G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
      8*midCount n/layer n (cut n)+beta n (align (cut n)))

theorem decayStrict (hn : 3 ≤ n) : 0 < 1-decay n := by
  have h : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

theorem early53 (c : Entropy28 n) (m : t.Marked) (u : t.CutInput) :
    w.Xi (A₁ r M)-w.sigma ≤ -t.P₀ + eta n*(q r w/d n) ∧
    0 ≤ eta n ∧ eta n ≤ power4 n ∧
    t.P₀ = (1-decay n)*(r.middle M).card+t.E/2 ∧ 0 ≤ t.P₀ := by
  have hn := c.boards.window.n3
  have e : 0 ≤ t.E := le_trans (mul_nonneg (exp_pos _).le t.nonneg.2.2.2) m.exponential
  have k : 0 ≤ t.P₀ := by
    unfold P₀
    exact add_nonneg (mul_nonneg (decayStrict hn).le (by positivity)) (by positivity)
  refine ⟨?_,by unfold eta; positivity,c.transfer.2.2,rfl,k⟩
  have a := u.widths.trans (mul_le_mul_of_nonneg_left c.middle (by positivity))
  have b := add_le_add (c.early.1.trans c.early.2) c.outside
  have d0 : 0 ≤ w.gap (r.before M) (primary n)/d n := by
    have s := pieces r M hn
    have p : primary n ≤ n := by simp [primary,endW]; omega
    have h := w.contact (r.before M) ((subset_union_left.trans s.1).trans s.2.1) _ p
    exact div_nonneg (sub_nonneg.mpr h.2) (by unfold d; positivity)
  have err := mul_le_mul b m.before d0 (by positivity)
  have h := (mul_le_mul_of_nonneg_right c.transfer.2.1 t.nonneg.2.2.2).trans m.exponential
  unfold eta at h
  unfold P₀ eta
  linarith only [u.earlyLate,u.outside,u.central,a,err,h]

structure NarrowInput (r : Reads ι n) (w : Book n M) : Prop where
  inside : both n (fun j => w.c (C r M) j/layer n j) -
    both n (fun j => w.c (A₁ r M) j/layer n j) ≤
    2/(n:ℝ)^11*(r.small M).card + beta n (narrowHead n)*(w.gap (A₁ r M) (primary n)/d n)
  height : (1-1/(n:ℝ)^12)*(r.small M).card ≤ (w.T (C r M)-w.T (A₁ r M))/d n
  width : ∀ a, increment r w a ≤ d n*(r.small M).card

structure RawHeight : Prop where
  cap : ∀ a, increment r w a ≤ d n*(r.small M).card
  floor : 3*power4 n < heightFloor n
  extra : outsideRate n*t.J ≤ power5 n
  raw : w.Xi (C r M)-w.sigma ≤ -t.P₀+(eta n+outsideRate n*t.J)*(q r w/d n)-
    heightFloor n*(r.small M).card-(increment r w false+increment r w true)/d n

theorem rawHeight54 (h : HeightMargins n) (m : t.Marked) (u : t.CutInput)
    (a : NarrowInput r w) : t.RawHeight := by
  have c := h.cost
  have hn := c.boards.window.n3
  have extra := (mul_le_mul_of_nonneg_left t.cap.2
    (show 0 ≤ outsideRate n by unfold outsideRate; positivity)).trans h.outside
  refine ⟨a.width,h.floor,extra,?_⟩
  have s := pieces r M hn
  have p : primary n ≤ n := by simp [primary,endW]; omega
  have ht := w.contact (A₁ r M) (s.1.trans s.2.1) _ p
  have d0 : 0 ≤ d n := by unfold d; positivity
  have e := mul_le_mul c.narrow (div_le_div_of_nonneg_right m.after d0)
    (div_nonneg (sub_nonneg.mpr ht.2) d0) (by unfold outsideRate; positivity)
  have j := (t.early53 c m u).1
  unfold Xi at j ⊢
  unfold increment heightFloor
  rw [show endW n false=n/2 by rfl]
  have m₁ := a.inside
  have m₂ := a.height
  simp only [add_div,sub_div,mul_div_assoc] at m₁ m₂ e j ⊢
  linarith only [m₁,m₂,e,j]

theorem relaxHeight54 (h : HeightMargins n) (raw : t.RawHeight) :
    w.Xi (C r M)-w.sigma ≤ -t.P₀+(power4 n+power5 n)*(q r w/d n)-
      3*power4 n*(increment r w true/d n) ∧
    q r w=increment r w true+w.kappa (C r M) true := by
  have win := h.cost.boards.window
  have hd : 0 < d n := by unfold d; exact_mod_cast win.mass.1
  obtain ⟨hq,hi,e⟩ := increases r w win.n3
  refine ⟨raw.raw.trans ?_,e⟩
  have cap : increment r w true/d n ≤ (r.small M).card :=
    (div_le_iff₀ hd).mpr (by rw [mul_comm]; exact raw.cap true)
  have a := mul_le_mul_of_nonneg_right (add_le_add h.cost.transfer.2.2 raw.extra)
    (div_nonneg hq hd.le)
  have b := mul_le_mul raw.floor.le cap (div_nonneg (hi true).1 hd.le) (le_trans (by norm_num : (0:ℝ) ≤ 1/2) (heightHalf win.n3))
  rw [add_div]
  linarith [div_nonneg (hi true).1 hd.le,div_nonneg (hi false).1 hd.le]

end Transport
end PermExit1P3
