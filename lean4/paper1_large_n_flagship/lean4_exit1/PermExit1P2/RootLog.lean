module

public import PermExit1P2.HighDegree
public import PermExit1P2.TinyApply

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Initial
variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}

theorem atRoot (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) (c : ℝ) :
    pot A Y b c 0 = density (layers A Y b) - density Y + shift L b c := by
  simp [pot,mean,orders,avg,answers,gap,Cursor.gap,Cursor.level,start,Cursor.occupation,
    Cursor.m,layers,density]

theorem afterFirst (A : LocalInput I L n2) (Y : Space K n A.s)
    (p : PrefixScale n b c) (laws : P2SliceInterface A) :
    density (layers A Y 1)-density Y ≤ pot A Y b c 0 := by
  let v := start A Y
  have a := initial A Y
  have z := a.range p (by simp)
  have f : ∀ j : ℕ, 1 ≤ j → j ≤ b →
      v.level 1 ≤ v.level j+j*loss L c ∅ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) (lossPos _ _ _))
    | succ j hj ih =>
      intro h
      obtain ⟨l,k⟩ := z.2.2 ((start A Y).occupation+j) (mem_Icc.mpr (by omega))
      have g := a.2.2.adjacent laws a.2.1 j (by have := z.2.1;omega)
      rw [a.1] at g
      have m := (repinned L p (by simp : (∅ : Flags n).card ≤ horizon n) l k).1
      rw [Nat.cast_succ]
      unfold v at *
      linarith only [ih (by omega),g,m]
  have r : loss L c ∅ ≤ costUnit n c*w₀ L c := by
    have l := bound p
    exact mul_le_mul_of_nonneg_left (totalMono L ∅ (by omega) (by omega)
      (by simp;exact l.2.2.1)) (by unfold costUnit;positivity)
  have d := f b (by have := p.fixed.1;omega) le_rfl
  have e (j) : v.level j = density (layers A Y j) := by
    simp [v,Cursor.level,start,Cursor.occupation,Cursor.m,density]
  rw [e,e] at d
  have y : (b:ℝ)*loss L c ∅ ≤ shift L b c := by
    unfold shift
    rw [mul_assoc]
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α:=ℝ) b]) r (lossPos _ _ _) (by positivity)
  rw [atRoot]
  linarith only [d,y]

theorem roomRoot (w : prefixRoom n 3 sam) (h : window n s) :
    _root_.Perm86.P2.Lex.Room n s sam := by
  have a := Tiny.rate.1
  have p : 1 ≤ _root_.Perm86.P2.Lex.depth n sam := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ sam*n/32)).mpr
    push_cast
    linarith [Tiny.sizeBound w]
  have u : (_root_.Perm86.P2.Lex.depth n sam:ℝ) ≤ sam*n/32 := Nat.floor_le (by positivity)
  have q := prefixSmall w
  norm_num at q
  have t : 0 ≤ power n 19 20 := by unfold power;positivity
  have l : 0 ≤ power n 3 4 := by unfold power;positivity
  exact ⟨a,Tiny.rate.2,p,by linarith [show |(s:ℝ)-n/2| ≤ 4*power n 3 4+10 from h]⟩

theorem rootEntropy (B : StrictMax A) (p : PrefixScale n b sam)
    (t : TinyScale n) (w : prefixRoom n 3 sam) {x : ℝ} (sample : SampleScale n x)
    (laws : P2SliceInterface A) (cols : ColumnLaws I L) (f : Tiny.coefficients I A.s) :
    let y := density B.Y.Y
    Tiny.entropyRate*log (1/y)*(y/n) ≤ pot A B.Y.Y b sam 0+y/n := by
  intro y
  have g := Tiny.physicalRank cols laws
  have h := (fixedFromHeads sample cols B.small).1
  have pos := mul_nonneg A.headNonneg (by positivity : 0 ≤ (n:ℝ)^(-100:ℤ))
  have u := commonLex15 (Tiny.neighbor laws g f)
    (Tiny.productStep (B:=B) (j:=0) f) (roomRoot w A.valid.2) pos (by rw [← g.total];exact h)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,k⟩ := u
  have l := afterFirst A B.Y.Y p laws
  have e := Tiny.shadowLoss t w B.tinyStart.1 pos
    (B.tinyStart.2.2.trans (mul_le_mul_of_nonneg_right
      (by linarith [B.tinyStart.1]) (by positivity)))
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have a : 0 < Tiny.factor := div_pos (by norm_num) Tiny.rate.1
  have eq : Tiny.entropyRate*log (1/y)*(y/n) =
      y*log (1/y)/(2*n*(2*Tiny.factor+1)) := by unfold Tiny.entropyRate;field_simp
  rw [eq]
  change y*log (1/y)/(2*n*(2*Tiny.factor+1)) -
    2*Tiny.factor/(2*Tiny.factor+1)*(224/(sam^2*n)*(A.B*(n:ℝ)^(-100:ℤ))) ≤
      density (layers A B.Y.Y 1)-density B.Y.Y at k
  rw [mul_comm] at e
  have m := (le_div_iff₀ hn).mpr e
  unfold y at *
  linarith only [k,m,l,pos]

theorem strictDifference (B : StrictMax A) :
    density (A.image B.Y.Y)-density B.Y.Y ≤ density B.Y.Y/(n:ℝ)^2 := by
  have h := B.strict
  rw [LocalInput.score] at h
  generalize B.Y.Y = U at h ⊢
  rw [zpow_neg,zpow_ofNat] at h
  rw [div_eq_mul_inv]
  linarith [div_nonneg A.headNonneg (sq_nonneg (n:ℝ))]
