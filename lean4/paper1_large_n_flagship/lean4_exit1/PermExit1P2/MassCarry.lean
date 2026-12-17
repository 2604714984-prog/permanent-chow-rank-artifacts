module

public import PermExit1P2.OpenRead

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

def mass (v : Cursor K n s) := min (v.level 0) (1-v.level 0)

theorem readNormal {w : Flow K n s} {T t : ℕ} {v : Cursor K n s} {i : Fin n}
    (live : w.valid 3 T) (ht : t < T) (hv : w.reached t v) (h : w.act v = .read i) :
    w.transition (fun x => x.level 0) v = v.level 0 := by
  have k := live t ht v hv i h
  have hi := v.fresh w.L w.cfg w.table (Or.inl h)
  obtain ⟨p,q⟩ := v.childLevels i hi w.L w.cfg 0 k.lower
  have r := v.weighted i 0 k.lower (by have := k.upper;omega)
  unfold Flow.transition Flow.θ Flow.child
  simp only [h,nextRead _ _ _ _ _ hi h,p,q]
  simpa only [localGap,Nat.cast_zero,add_zero] using r

theorem carry {w : Flow K n s} {T t : ℕ} (live : w.valid 3 T) (ht : t < T)
    (read : ∀ v, w.reached t v → ∃ i, w.act v = .read i) :
    w.mean (t+1) mass ≤ w.mean t mass := by
  rw [Flow.mean]
  apply live.mono ht.le
  intro v hv
  obtain ⟨i,h⟩ := read v hv
  have e := readNormal live ht hv h
  obtain ⟨p,q⟩ := live.probability ht hv
  rw [← sub_nonneg] at q
  unfold Flow.transition mixMean at e ⊢
  apply le_min
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) p)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) q)) e.le
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) p)
    (mul_le_mul_of_nonneg_left (min_le_right _ _) q)) ?_
  linarith

theorem point {p d cost y x z N : ℝ} (n : 0 < N) (hc : 0 < y) (hz : 0 < z)
    (hx : 0 ≤ x) (k : 0 ≤ cost)
    (h : d ≤ y/N → x ≤ p ∧ p ≤ 1-x → z ≤ cost) :
    min p (1-p) ≤ (N/y)*|d|+(1/z)*cost+x := by
  by_cases a : min p (1-p) ≤ x
  · exact le_add_of_nonneg_of_le (by positivity) a
  by_cases b : d ≤ y/N
  · have e := lt_min_iff.mp (lt_of_not_ge a)
    have f := h b ⟨e.1.le,by linarith [e.2]⟩
    have t : 1 ≤ (1/z)*cost := by rw [one_div,inv_mul_eq_div];exact (one_le_div hz).mpr f
    linarith [min_le_left p (1-p),min_le_right p (1-p),show 0 ≤ N/y*|d| by positivity]
  have r : 1 ≤ (N/y)*|d| := by
    rw [div_mul_eq_mul_div,one_le_div hc,mul_comm]
    exact (div_le_iff₀ n).mp ((le_of_not_ge b).trans (le_abs_self _))
  linarith [min_le_left p (1-p),min_le_right p (1-p),show 0 ≤ (1/z)*cost by positivity]
