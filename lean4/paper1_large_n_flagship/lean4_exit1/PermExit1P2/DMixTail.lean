module

public import PermExit1P2.ReadUrn
public import PermExit1P2.MomTail

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule Filter
open Initial
universe u
variable {K : Type u} [Field K] {n s b t j : ℕ} {c : ℝ}
  {L : Parent K n} {R : Flags n} {src : P2NumericInterface}

def bad (t : ℕ) (v : Cursor K n s) :=
  if power n 3 4 < |(v.hits.card:ℝ)-t*(s:ℝ)/n| then (1:ℝ) else 0

theorem draw (k : ℕ) (x : ℝ) (v : Cursor K n s) (lo : 0 < v.occupation)
    (hi : v.occupation < v.m) (h : v.R.card < k) (i : Fin n) (hf : i ∉ v.R) :
    branch i (Ending.rest k x) v = Ending.rest k x v := by
  have t : i ∉ v.hits := fun a => hf (v.subset a)
  have a : (move v i true).occupation=v.occupation-1 := by
    simp [Cursor.occupation,move,card_insert_of_notMem t,Nat.sub_sub]
  have b (z) : (move v i z).m=v.m-1 := by
    simp [Cursor.m,move,card_insert_of_notMem hf,Nat.sub_sub]
  have c : (move v i false).occupation=v.occupation := rfl
  have d (z) : (move v i z).R.card=v.R.card+1 := card_insert_of_notMem hf
  have l : (move v i true).hits.card=v.hits.card+1 := card_insert_of_notMem t
  have r : (move v i false).hits=v.hits := rfl
  unfold branch Cursor.fraction Ending.rest
  simp only [d,a,b,c,l,r,ite_eq_left (show v.R.card+1 ≤ k from h),ite_eq_left h.le]
  conv_rhs =>
    rw [show k-v.R.card=k-(v.R.card+1)+1 by omega,
        show v.m-v.occupation=v.m-1-v.occupation+1 by omega]
    arg 2
    rw [show v.occupation=v.occupation-1+1 by omega]
  rw [urn]
  have u : ((↑(v.occupation-1:ℕ):ℝ)+1)/((↑(v.occupation-1:ℕ):ℝ)+↑(v.m-1-v.occupation:ℕ)+2) =
      (v.occupation:ℝ)/v.m := by
    rw [← Nat.cast_one (R:=ℝ),← Nat.cast_add,Nat.sub_add_cancel lo]
    congr 1
    exact_mod_cast (show v.occupation-1+(v.m-1-v.occupation)+2=v.m by omega)
  simp only [u,show v.m-1-(v.occupation-1)=v.m-1-v.occupation+1 by omega,
    Nat.sub_add_cancel lo,show ∀ j : ℕ, j+1+v.hits.card=j+(v.hits.card+1) from fun j => by omega]
  rfl

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {Y : Space K n A.s} {r : History n}

theorem beforeEnd (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (hr : r ∈ orders n j) (hj : j ≤ t) (ht : t ≤ horizon n) (x : ℝ) :
    answers A Y r (Ending.rest t x) = deviation n A.s t x := by
  induction j generalizing r with
  | zero =>
    have e : r = [] := by simpa [orders] using hr
    rw [e,answers]
    change Ending.rest t x (start A Y) = _
    simp [Ending.rest,start,Cursor.occupation,Cursor.m,Ending.bad,deviation,hyperMean]
  | succ j ih =>
    obtain ⟨u,hu,o⟩ := mem_biUnion.mp hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp o
    rw [answerStep,← ih hu (by omega)]
    have g (v : Cursor K n A.s) (hv : Regular A u.toFinset v) :
        branch i (Ending.rest t x) v = Ending.rest t x v := by
      have sz := (ordered u hu).2.2.1
      obtain ⟨a,d,_⟩ := hv.range p (by omega)
      apply draw t x v (by omega) (by omega)
      · rw [hv.1];omega
      rw [hv.1]
      exact mem_compl.mp hi
    exact le_antisymm (answerMono p laws hu (by omega) (fun v hv => (g v hv).le))
      (answerMono p laws hu (by omega) (fun v hv => (g v hv).ge))

theorem bad_cap (p : PrefixScale n b c) (laws : P2SliceInterface A)
    (hr : r ∈ orders n t) (ht : (t:ℝ) ≤ 2*power n 19 20) :
    answers A Y r (bad t) ≤ 2*exp (-power n 11 20) := by
  have time : t ≤ horizon n := by exact_mod_cast ht.trans (Nat.le_ceil _)
  have h : answers A Y r (bad t) ≤ answers A Y r (Ending.rest t (power n 3 4)) := by
    apply answerMono p laws hr time
    intro v hv
    have eq : v.R.card = t := by rw [hv.1,(ordered r hr).2.2.1]
    simp only [bad,Ending.rest,eq,le_refl,ite_true,Nat.sub_self,urn,Nat.zero_add,Ending.bad]
    split_ifs <;> norm_num
    linarith
  rw [beforeEnd p laws hr le_rfl time] at h
  refine h.trans ?_
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨a,d,e,_⟩ := bound p
  obtain ⟨z,v⟩ := hypergeomStrong n A.s t (by omega) (by have := A.valid.1;omega)
    (by omega) (power n 3 4) (by unfold power;positivity)
  rcases Nat.eq_zero_or_pos t with l|l
  · rw [z l];positivity
  apply (v l).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [exp_le_exp,div_le_iff₀ (by positivity)]
  have k : power n 11 20 * power n 19 20 = power n 3 4 ^ 2 := by
    rw [power,power,power,← Real.rpow_add hn,← Real.rpow_mul_natCast hn.le]
    norm_num
  linarith only [k,mul_le_mul_of_nonneg_left ht
    (show 0 ≤ power n 11 20 by unfold power;positivity)]

theorem bad_coarse (a : CoarseScale src n) (laws : P2SliceInterface A)
    (hr : r ∈ orders n t) (ht : (t:ℝ) ≤ 2*power n 19 20) :
    answers A Y r (bad t) ≤ log n/n :=
  (bad_cap (a.high 3 (.inl rfl)).prefix laws hr ht).trans a.absorb.2

theorem fine_ratio (a : MomentScale src n b) (hn : 0 < n)
    {y : ℝ} (hy : 0 < y) (hlog : log (1/y) ≤ a.tiny.constants.logCap*√n*log n) :
    2*exp (-power n 11 20) ≤ 2*a.badRatio*(y/n) := by
  have w : a.caps.bad ≤ 1 := a.relative.2.trans (by norm_num)
  have z := mul_le_mul_of_nonneg_right w (show 0 ≤ power n 11 20 by unfold power;positivity)
  have v : exp (-power n 11 20)*y⁻¹ ≤ exp (-a.caps.bad*power n 11 20+
      a.tiny.constants.logCap*√n*log n) := by
    rw [← one_div,← Real.exp_log (by positivity : 0 < 1/y),← Real.exp_add,Real.exp_le_exp]
    linarith only [hlog,z]
  have e := mul_le_mul_of_nonneg_right v hy.le
  rw [mul_assoc,inv_mul_cancel₀ hy.ne',mul_one] at e
  unfold MomentScale.badRatio MomentCaps.badRatio
  field_simp
  simpa only [neg_mul,mul_comm a.caps.bad] using e

theorem fine_half (a : MomentScale src n b) (he : 1 ≤ a.caps.err) (hn : 1 ≤ n) :
    2*a.badRatio ≤ 1 := by
  have l := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ n)
  have h : 0 ≤ a.badRatio := by unfold MomentScale.badRatio MomentCaps.badRatio;positivity
  have g := a.absorb.1
  change _ * (a.badRatio+_+_+_+_) ≤ _ at g
  have aux (x : ℝ) (hx : a.badRatio ≤ x) : a.badRatio ≤ a.caps.err*x :=
    hx.trans (le_mul_of_one_le_left (h.trans hx) he)
  have t := g.trans' (aux _ (by
    unfold power
    exact le_trans (le_trans (le_trans (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_right (by positivity))) (le_add_of_nonneg_right (by positivity)))
        (le_add_of_nonneg_right (by positivity))))
  linarith

theorem bad_fine (B : StrictMax A) (a : MomentScale src n b)
    (bd : Tiny.Board A (smallSpan n)) (alg : Tiny.AlgebraLaws A) (cols : ColumnLaws I L)
    (laws : P2SliceInterface A) (f : Tiny.coefficients I (A.s+smallSpan n))
    {x : ℝ} (sample : SampleScale n x) (w : prefixRoom n 3 sam)
    (price : a.tiny.constants.lex=Tiny.entropyRate)
    (he : 1 ≤ a.caps.err) (hr : r ∈ orders n t) (ht : (t:ℝ) ≤ 2*power n 19 20) :
    answers A B.Y.Y r (bad t) ≤ density B.Y.Y/n := by
  obtain ⟨y,_,_,z⟩ := tiny16 B a.tiny bd alg cols laws f sample w price
  refine (bad_cap (a.high 3 (.inl rfl)).prefix laws hr ht).trans ?_
  exact (fine_ratio a (by omega) y z).trans (mul_le_of_le_one_left (by positivity)
    (fine_half a he (by omega)))

end Perm86.P2.DMix
