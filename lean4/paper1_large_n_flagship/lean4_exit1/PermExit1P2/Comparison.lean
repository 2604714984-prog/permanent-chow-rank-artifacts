module

public import PermExit1P2.Absorption
public import PermExit1P2.Maximizer
public import PermExit1P2.Tangent

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {src : P2NumericInterface} {n b : ℕ} {e : EndPlan src}

theorem tinyLog (t : TinyScale n) {x y : ℝ} (hy : 0 < y) (hx : 0 < x)
    (scale : x ≤ (2*n:ℝ)^smallSpan n*y)
    (shadow : t.constants.lex*log (1/x) ≤ t.constants.ratio*√n+1) :
    log (1/y) ≤ t.constants.logCap*√n*log n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by have := t.subboard.1;omega)
  have h := log_le_log hx scale
  rw [log_mul (by positivity) hy.ne',log_pow] at h
  have he := (le_div_iff₀ t.logCap.1).mpr (by rw [mul_comm];exact shadow :
    log (1/x)*t.constants.lex ≤ t.constants.ratio*√n+1)
  simp only [one_div, log_inv] at he ⊢
  linarith [t.logCap.2.2.2]

def momentRemainder (t : MomentScale src n b) :=
  t.caps.err*(t.badRatio+power n (-1) 20+power n (-3) 40+
    power n (-1) 40*log n+power n (-1) 4*(log n)^2)

theorem relativeAbsorption (t : MomentScale src n b) {y z Δ : ℝ} (hy : 0 < y)
    (hd : 0 ≤ Δ) (strict : z-y ≤ y/(n:ℝ)^2)
    (comparison : Δ+y-z ≤ (t.caps.err+1)*(y/n)+momentRemainder t*Δ)
    (entropy : b=3 → t.tiny.constants.lex*log (1/y)*(y/n) ≤ Δ+2*(y/n)) :
    Δ ≤ t.caps.C*y/n ∧ (b=3 → exp (-t.root) ≤ y) := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast t.tiny.subboard.1
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : y/(n:ℝ)^2 ≤ y/n :=
    div_le_div_of_nonneg_left hy.le h₀ (by nlinarith)
  have h₂ : momentRemainder t ≤ 1/2 := t.absorb.1
  have hp : 0 < y/n := by positivity
  have h : Δ ≤ t.caps.C*(y/n) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right t.absorb.2 hp.le)
    linarith [mul_le_mul_of_nonneg_right h₂ hd]
  refine ⟨by rwa [mul_div_assoc],fun hb => ?_⟩
  have he : t.tiny.constants.lex*log (1/y) ≤ t.caps.C+2 := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [entropy hb,h]
  have hx : log (1/y) ≤ t.root := (le_div_iff₀ t.tiny.logCap.1).mpr (by rw [mul_comm];exact he)
  rw [one_div,log_inv] at hx
  rw [← exp_log hy,exp_le_exp]
  linarith

theorem coarseComparison (t : CoarseScale src n) {y z Y Z Δ : ℝ}
    (hd : 0 ≤ Δ) (opt : Y-Z ≤ y-z)
    (comp : Δ+y-z ≤ t.caps.big*log n/n+
      t.caps.big*(power n (-1) 5*√(log n)+power n (-1) 20)*Δ) :
    Y-t.caps.big*log n/n ≤ Z := by
  linarith only [opt,comp,mul_le_mul_of_nonneg_right t.absorb.1 hd,hd]

theorem openingEstimate (o : OpeningScale n e) (cost : ℕ → ℝ) (density : ℕ → ℝ)
    (sum : ∑ j ∈ range o.data.T, cost j ≤ o.data.cap)
    (mid : ∀ j < o.data.T, density j ≤ o.data.ξ+o.data.cap/o.data.C+cost j/o.gap.constants.gap)
    (carry : ∀ j < o.data.T, density o.data.T ≤ density j) : density o.data.T ≤ e.span.ζ := by
  obtain ⟨ht,_,_,hξ,hc,hg⟩ := o.length
  have hp : 0 < (o.data.T:ℝ) := by exact_mod_cast ht
  have g : ∑ j ∈ range o.data.T, cost j ≤ ∑ _j ∈ range o.data.T, o.data.cap/o.data.T := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne']
    exact sum
  obtain ⟨j,hj,he⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) g
  have hx := div_le_div_of_nonneg_right he o.gap.transfer.2.2.1.le
  rw [div_div] at hx
  exact (carry j (mem_range.mp hj)).trans ((mid j (mem_range.mp hj)).trans (by linarith [e.order.2.2.2.1]))

theorem outputMean {m u : ℝ} (y₁ y₀ : ℝ) :
    mixMean ((u+2)/m) y₁ y₀ = mixMean (u/m) y₁ y₀+2*(y₁-y₀)/m := by
  unfold mixMean
  ring

theorem pathRatio (t : ReturnScale n e) (k : ℕ) (hk : k ≤ t.quad.T)
    (f : ℕ → ℝ) (h : ∀ j < k, 0 ≤ f j ∧ f j ≤ 1+8/(n:ℝ)) :
    ∏ j ∈ range k, f j ≤ 1+16*(t.quad.T:ℝ)/n := by
  apply le_trans _ t.change.1
  apply le_trans _ (pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity) :
    1 ≤ 1+8/(n:ℝ)) hk)
  exact (prod_le_prod₀ (fun i hi => (h i (mem_range.mp hi)).1)
    (fun i hi => (h i (mem_range.mp hi)).2)).trans_eq (by rw [prod_const,card_range])

theorem returnContradiction {p : NumericPlan src} (a : LocalNumeric p n)
    {y z A S next : ℝ} (hy : y ≤ 1) (hnx : 0 ≤ next)
    (sel : (1+3/(p.end.span.L:ℝ))*S-A+next ≤ p.end.base.caps.read*p.end.span.excess+
      a.all.quad.sel.tree.selectionError)
    (ret : 2/(n:ℝ)*(p.c₀+A-(1+3/(p.end.span.L:ℝ))*S-
      p.end.quadratic.cost*√p.end.span.ζ-a.all.residual) ≤ z-y) :
    y/(n:ℝ)^2 < z-y := by
  have hn : 0 < (n:ℝ) := by
    have := a.all.quad.sel.tree.raised.head.1
    exact_mod_cast (show 0 < n by omega)
  have hp : 0 < p.c₀ := (p.end.base.uniform _ le_rfl).2.1
  have hr := (div_lt_iff₀ hp).mp a.room
  have he := (abs_lt.mp a.margin).2
  rw [NumericPlan.remainder,planError,dite_eq_left a.large] at he
  change a.all.quad.sel.tree.selectionError+a.all.residual < p.c₀/6 at he
  have hcost : p.end.base.caps.read*p.end.span.excess+p.end.quadratic.cost*√p.end.span.ζ < p.c₀/3 :=
    p.end.loss
  apply lt_of_lt_of_le _ ret
  field_simp
  have hb : p.c₀/2 ≤ p.c₀+A-(1+3/(p.end.span.L:ℝ))*S-
      p.end.quadratic.cost*√p.end.span.ζ-a.all.residual := by linarith
  linarith [mul_le_mul_of_nonneg_left hb hn.le]

universe u
variable {K : Type u} [Field K] [CharZero K] {L : Parent K n} {n2 : 2 ≤ n}
    {I : P2BridgeInterface K n} {A : LocalInput I L n2}

theorem coarseToInput (t : CoarseScale src n) (B : Maximizer A 0)
    (Δ : ℝ) (hd : 0 ≤ Δ)
    (comp : Δ+density B.Y-density (A.image B.Y) ≤ t.caps.big*log n/n+
      t.caps.big*(power n (-1) 5*√(log n)+power n (-1) 20)*Δ) :
    density A.Y_in-t.caps.big*log n/n ≤ density (A.image A.Y_in) := by
  have opt := B.optimal A.Y_in le_rfl
  simp only [LocalInput.score,add_zero,one_mul] at opt
  exact coarseComparison t hd opt comp

def arrowCount (A : LocalInput I L n2) :=
  (A.endpoints 0-A.heads 0)/2 + (A.endpoints 1-A.heads 1)/2

theorem arrowCountBound (A : LocalInput I L n2) :
    arrowCount A ≤ n ∧ (arrowCount A:ℝ) ≤ 5*power n 3 4 := by
  have a : aligned n (A.endpoints 0) (A.heads 0) := (A.least 0).1
  have b : aligned n (A.endpoints 1) (A.heads 1) := (A.least 1).1
  have e := A.complement
  have u := (A.legal 0).2
  have v := (A.legal 1).2
  have h : arrowCount A ≤ headOffset n := by
    unfold aligned at a b
    unfold arrowCount
    omega
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h₂ : 1 ≤ power n 3 4 := Real.one_le_rpow h₁ (by norm_num)
  have g := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*power n 3 4)
  have h₃ : (arrowCount A:ℝ) ≤ headOffset n := by exact_mod_cast h
  unfold headOffset at h₃
  exact ⟨by unfold arrowCount;omega,by linarith⟩
