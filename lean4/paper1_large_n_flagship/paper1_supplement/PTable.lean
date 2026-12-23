import PTableLive
import PRates
import PermExit1P2.GFine
import PermExit1P2.SamplePlan
import PermExit1P2.OpenRoot

/-! Lemma `lem:a-bound-for-every-flag-table`. Each fixed b has its own
moment scale and numerical threshold. The tree, the flags and the answers
are shared with the three-step calculation. -/

noncomputable section
namespace Paper1
open Perm86.P2 Real Finset Filter

universe u
variable {K : Type u} [Field K] [CharZero K] {n b k T : ℕ} {ρ : ℝ}
    {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}

/-- The given flag and testing rates imply the range used by the reserve. -/
theorem tableRate (cfg : TreeConfig n) : 0 < cfg.rates.ρ ∧ cfg.rates.ρ < 1/4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := cfg.order
  refine ⟨h₃,?_⟩
  by_contra! h
  linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1-cfg.span.rate)]

/-- Every set read during the compulsory opening passes the stopping test. -/
theorem tableOpening (op : ℕ) (hp : 0 < ρ) (hu : ρ < 1/4) :
    ∀ᶠ n : ℕ in atTop, ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n)
      (n2 : 2 ≤ n) (A : LocalInput (Ground.bridge K n) L n2) (_B : StrictMax A)
      (R : Flags n), R.card ≤ op → forcedMean L R ρ ≤ ρ^2/100 := by
  obtain ⟨r,lim,N,hN⟩ := sampleUniform hp (by linarith)
  have e := lim.const_mul ((ρ^op)⁻¹)
  rw [mul_zero] at e
  filter_upwards [eventually_ge_atTop N,
    e.eventually (gt_mem_nhds (show 0 < ρ^2/100 by positivity))] with n hn he K _ _ L n2 A B R hR
  obtain ⟨a,ha⟩ := hN n hn
  have mean := ((part2_1 A a (Ground.columns L n2)).2.2 B.small).2.2.1
  rw [SampleScale.error,ha] at mean
  exact (fixedRateForced L hp (by linarith) R hR).2.trans
    ((mul_le_mul_of_nonneg_left mean (by positivity)).trans he.le)

theorem TableReserve.root (a : TableReserve n T b k ρ) (hb : 1 ≤ b)
    (tree : ReadTree A B cfg) (laws : P2SliceInterface A)
    (pass : forcedMean L ∅ ρ ≤ ρ^2/100) :
    -(b:ℝ)/n ≤ tree.root.gap b := by
  let i : Fin n := ⟨0,by omega⟩
  have hi : i ∈ tree.root.free := by simp [Cursor.free,ReadTree.root]
  have g := a.band hb (v:=tree.root) laws (tree.common laws ∅ (t:=0) rfl)
    (by simp [ReadTree.root]) pass cfg i hi
  have h := g.step.basic.1
  rw [tree.root.weighted i b g.lower g.upper,
      tree.root.weighted i 0 g.lower (by have := g.upper;omega)] at h
  rw [neg_div,neg_le_iff_add_nonneg]
  simpa only [Cursor.gap,mul_one_div,add_comm] using h

private def DegreeEstimate (b : ℕ) (C : ℝ) : Prop :=
  ∀ (op : ℕ) (ρ : ℝ), 0 < ρ → ρ < 1/4 →
    ∀ᶠ n : ℕ in atTop, ∀ (cfg : TreeConfig n), cfg.rates.ρ = ρ →
      ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (n2 : 2 ≤ n)
        (A : LocalInput (Ground.bridge K n) L n2) (B : StrictMax A)
        (tree : ReadTree A B cfg) (ξ : Flags n) (t : ℕ), t ≤ op + trialLimit n →
        let w := tree.flow ξ
        tree.root.shifted b ≤ C/n ∧
        (∀ v, w.reached t v → -(b:ℝ)/n ≤ v.gap b) ∧
        fixedMean univ (fun W => |(w.follow W t).gap b|) A.s ≤ (2*C+2*b+4)/n ∧
        ∑ i ∈ range t, fixedMean univ (fun W => w.pay (w.follow W i)) A.s ≤ 2*C/b

private theorem degreeEstimate (b : ℕ) (hb : 3 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ DegreeEstimate.{u} b C := by
  obtain ⟨p,N,_,hp⟩ := part2_2.{u} b hb
  let C := (p.fine p.N le_rfl).caps.K
  have hC : 0 < C := by
    have h : 2*(b:ℝ)+4 ≤ C := (p.fine p.N le_rfl).budget.2.1
    exact lt_of_lt_of_le (by positivity) h
  refine ⟨C,hC,?_⟩
  intro op ρ lo hi
  obtain ⟨M,_,discount⟩ := p.eventualDiscount op
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,
    tableReserveEventually op b lo hi,tableOpening.{u} op lo hi]
    with n hn hm hreserve hope cfg he K _ _ L n2 A B tree ξ t ht
  obtain ⟨k,r⟩ := hreserve
  obtain ⟨hnp,fine⟩ := hp n hn
  let m := p.fine n hnp
  have cap : tree.root.shifted b ≤ C/n := by
    have d := Starting.capOfDelta tree m (fine K L n2 A B).1
    have eq : m.caps = (p.fine p.N le_rfl).caps := (p.uniform n p.N hnp le_rfl).1
    rw [eq] at d
    exact d
  have laws := Ground.slices (A:=A) (Ground.columns L n2)
  have live := r.valid (by omega) tree laws he ξ
  have start := r.root (by omega) tree laws (hope K L n2 A B ∅ (by simp))
  have disc : Discount m (op + trialLimit n) := (discount n hm hnp).2.2.2
  obtain ⟨gap,pay⟩ := live.budget start (by omega) m.driftBound.1 cap disc t ht
  refine ⟨cap,live.lower start ht,?_,?_⟩
  · exact (tree.answerLaw ξ live t ht (fun v => |v.gap b|)).trans_le gap
  · apply le_trans _ pay
    exact sum_le_sum fun i hi =>
      (tree.answerLaw ξ live i ((mem_range.mp hi).le.trans ht) (tree.flow ξ).pay).le

set_option maxHeartbeats 700000 in
/-- A single family of drift constants works for all fixed degrees b ≥ 3.
The threshold may depend on b, opening length and the testing rate.
The degree-three charge includes the opening reads, including on tables
that later stop. No relation between b and the selection span is assumed. -/
theorem everyFlagTable :
    ∃ C : ℕ → ℝ, (∀ b, 3 ≤ b → 0 < C b) ∧
      ∀ b : ℕ, 3 ≤ b → ∀ (op : ℕ) (ρ : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ (cfg : TreeConfig n), cfg.opening = op → cfg.rates.ρ = ρ →
          ∀ (K : Type u) [Field K] [CharZero K] (L : Parent K n) (n2 : 2 ≤ n)
            (A : LocalInput (Ground.bridge K n) L n2) (B : StrictMax A)
            (tree : ReadTree A B cfg) (ξ : Flags n) (t : ℕ), t ≤ op + trialLimit n →
            let w := tree.flow ξ
            tree.root.shifted b ≤ C b/n ∧ tree.root.shifted 3 ≤ C 3/n ∧
            (∀ v, w.reached t v → -(b:ℝ)/n ≤ v.gap b) ∧
            fixedMean univ (fun W => |(w.follow W t).gap b|) A.s ≤ (2*C b+2*b+4)/n ∧
            ∑ i ∈ range t, fixedMean univ (fun W => w.pay (w.follow W i)) A.s ≤ 2*C 3/3 := by
  have h : ∀ b : ℕ, ∃ D : ℝ, 0 < D ∧ DegreeEstimate.{u} (max b 3) D :=
    fun b => degreeEstimate _ (le_max_right _ _)
  choose C hC using h
  have bound (b : ℕ) (hb : 3 ≤ b) : DegreeEstimate.{u} b (C b) := by
    simpa only [max_eq_left hb] using (hC b).2
  refine ⟨C,fun b _ => (hC b).1,?_⟩
  intro b hb op ρ
  by_cases p : 0 < ρ ∧ ρ < 1/4
  · filter_upwards [bound b hb op ρ p.1 p.2,bound 3 le_rfl op ρ p.1 p.2]
      with n hn h₃ cfg _ he K _ _ L n2 A B tree ξ t ht
    obtain ⟨cap,lower,gap,_⟩ := hn cfg he K L n2 A B tree ξ t ht
    obtain ⟨cap₃,_,_,fee⟩ := h₃ cfg he K L n2 A B tree ξ t ht
    exact ⟨cap,cap₃,lower,gap,by simpa using fee⟩
  · exact Eventually.of_forall fun _ cfg _ he => (p (he ▸ tableRate cfg)).elim

end Paper1
