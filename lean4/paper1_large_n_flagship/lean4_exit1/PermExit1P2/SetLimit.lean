module

public import PermExit1P2.LeafMean

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {src : P2NumericInterface}
    {e : EndPlan src} {r : TreeScale n e} {q : SelectScale n e}

open Filter
open scoped Topology

def setEnvelope (e : EndPlan src) (C : ℝ) (n : ℕ) :=
  mesh n*siteBudget e+(1+mesh n)*(2*shrink n*siteFactor e)+2*C*(siteBudget e/√(log n))

theorem setEnvelopeLimit (e : EndPlan src) (C : ℝ) :
    Tendsto (setEnvelope e C) atTop (𝓝 0) := by
  have nat : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have a : Tendsto (fun n => power n (-1) 4) atTop (𝓝 0) := by
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp nat
  have b : Tendsto shrink atTop (𝓝 0) := by
    unfold shrink
    simpa only [power,neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/20)).comp nat
  have d : Tendsto mesh atTop (𝓝 0) := by
    have g := (((a.const_mul 4).add (nat.inv_tendsto_atTop.const_mul 10)).add
      (b.const_mul 2)).const_mul 8
    unfold mesh
    simpa only [mul_zero,add_zero,Pi.inv_apply,shrink] using g
  have f : Tendsto (fun n : ℕ => (√(log n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp nat)).inv_tendsto_atTop
  have g := ((d.mul_const (siteBudget e)).add
    ((d.const_add 1).mul ((b.const_mul 2).mul_const (siteFactor e)))).add
      ((f.const_mul (siteBudget e)).const_mul (2*C))
  unfold setEnvelope
  simpa only [div_eq_mul_inv,mul_zero,zero_mul,add_zero] using g

theorem sitePositive (e : EndPlan src) : 0 ≤ siteFactor e := by
  unfold siteFactor
  linarith [e.base.read.1,e.base.read.2]

theorem setEnvelopeNonneg (q : SelectScale n e) {C : ℝ} (hc : 0 < C) :
    0 ≤ setEnvelope e C n := by
  have d := meshPositive n
  have f := sitePositive e
  have u := q.score
  have a := e.base.read.2
  have b : 0 ≤ siteBudget e := by unfold siteBudget;positivity
  unfold setEnvelope shrink power
  positivity

theorem envelopePayment (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (caps : TableLaw tree q.tree.threeFine) (laws : P2SliceInterface A)
    {ξ : Flags n} (good : Good q.tree L tree.openSites ξ)
    {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t ξ ≤ e.base.caps.read*e.span.excess+q.tree.selectionError)
    {C : ℝ} (hc : 0 < C) (H : Flags n → Flags n)
    (size : LeafSets (tree.flow ξ) (q.tree.opening.data.T+t) C H) :
    subsetMean (tree.flow ξ) (q.tree.opening.data.T+t) H ≤ tree.skipTotal t ξ+setEnvelope e C n := by
  obtain ⟨a,b⟩ := scoreBudget q tree caps ht score
  obtain ⟨u,v⟩ := shortTime q ht
  have p := meshPositive n
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right v (sitePositive e))
    (by positivity : 0 ≤ 1+mesh n)
  have f := mul_le_mul_of_nonneg_right u (tree.chargesNonneg ξ t).2
  have g := ReadTree.leafMeanBound q tree laws caps good ht C H size
  dsimp only at g
  unfold setEnvelope
  linarith only [g,d,mul_le_mul_of_nonneg_left f hc.le,mul_le_mul_of_nonneg_left b hc.le,
    mul_le_mul_of_nonneg_left a p]

def leafExcess (tree : ReadTree A B r.config) (t : ℕ) (ξ : Flags n) (C : ℝ) :=
  insert (0:ℝ) {z | ∃ H, LeafSets (tree.flow ξ) (r.opening.data.T+t) C H ∧
    z = max (subsetMean (tree.flow ξ) (r.opening.data.T+t) H-tree.skipTotal t ξ) 0}

def setsError (tree : ReadTree A B r.config) (t : ℕ) (ξ : Flags n) (C : ℝ) :=
  sSup (leafExcess tree t ξ C)

theorem setsBound (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (caps : TableLaw tree q.tree.threeFine) (laws : P2SliceInterface A)
    {ξ : Flags n} (good : Good q.tree L tree.openSites ξ)
    {t : ℕ} (ht : t ∈ Ico (firstTrial n) (trialLimit n))
    (score : tree.costAt t ξ ≤ e.base.caps.read*e.span.excess+q.tree.selectionError)
    {C : ℝ} (hc : 0 < C) :
    setsError tree t ξ C ∈ Set.Icc 0 (setEnvelope e C n) ∧
    ∀ H, LeafSets (tree.flow ξ) (q.tree.opening.data.T+t) C H →
    subsetMean (tree.flow ξ) (q.tree.opening.data.T+t) H ≤ tree.skipTotal t ξ+setsError tree t ξ C := by
  have h := setEnvelopeNonneg q hc
  have u : ∀ z ∈ leafExcess tree t ξ C, z ≤ setEnvelope e C n := by
    rintro z (rfl|⟨H,size,rfl⟩)
    · exact h
    · exact max_le (by linarith only [envelopePayment q tree caps laws good ht score hc H size]) h
  have b : BddAbove (leafExcess tree t ξ C) := ⟨_,u⟩
  have z : (0:ℝ) ∈ leafExcess tree t ξ C := Set.mem_insert _ _
  refine ⟨⟨le_csSup b z,csSup_le ⟨_,z⟩ u⟩,fun H size => ?_⟩
  rw [add_comm (tree.skipTotal t ξ),← sub_le_iff_le_add]
  apply (le_max_left _ 0).trans
  exact le_csSup b (Set.mem_insert_of_mem _ ⟨H,size,rfl⟩)

theorem part2_5 (q : SelectScale n e) (tree : ReadTree A B q.tree.config)
    (caps : TableLaw tree q.tree.threeFine) (columns : ColumnLaws I L) (laws : P2SliceInterface A) :
    ∃ t ∈ Ico (firstTrial n) (trialLimit n),
      t*flagAvg e.span.rate (tree.nextFee t) ≤ 40*e.base.caps.read/(e.span.rate*log n) ∧
      ∃ ξ, Good q.tree L tree.openSites ξ ∧ tree.costAt t ξ ≤ tree.price t ∧
        tree.price t ≤ e.base.caps.read*e.span.excess+q.tree.selectionError ∧
        ∀ C : ℝ, 0 < C →
          setsError tree t ξ C ∈ Set.Icc 0 (setEnvelope e C n) ∧
          Tendsto (setEnvelope e C) atTop (𝓝 0) ∧
          ∀ H, LeafSets (tree.flow ξ) (q.tree.opening.data.T+t) C H →
            subsetMean (tree.flow ξ) (q.tree.opening.data.T+t) H ≤
            tree.skipTotal t ξ+setsError tree t ξ C := by
  obtain ⟨t,ht,cut,ξ,good,f,g⟩ := ReadTree.cutoff q tree caps columns
  refine ⟨t,ht,cut,ξ,good,f,g,fun C hc => ?_⟩
  have h := setsBound q tree caps laws good ht (f.trans g) hc
  exact ⟨h.1,setEnvelopeLimit e C,h.2⟩
