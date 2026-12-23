import PScalarMin
import PShort

/-! Equations (28)–(30) and the two error terms between them.
All quantities refer to the same ordered ordinary expansion. -/
noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
namespace Paper1.ScalarBand
open Finset PermExit1 PermExit1P3 Real Perm86.Merge.W
open PermExit1P3.Book PermExit1P3.Transport PermExit1P3.Split44
open scoped Classical
universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {w : ι → K} {h : 2 ≤ n}

/-- Lemmas 54 and 55 on the actual family. In particular the bound
for the hard positions and its combination with the first cut use the
same normalized gap R. Neither the marked estimates nor the band
identity is a hypothesis. -/
theorem equations28_30 (hn : Passage.start.{u} ≤ n) (ht : TrueTable w L)
    (nw : ∀ i, w i ≠ 0) (nz : ∀ i j, L i j ≠ 0) (o : Split44 (reads L h) univ) :
    let b := ledger L h univ
    let r := reads L h
    let X := r.middle univ
    let D₁ := r.before univ
    let A := A₁ r univ
    let t := Arrange.transport L h o (Passage.tall hn).window.n3
    let R := b.gap D₁ (primary n)/d n
    let β := beta n (align (cut n))
    let ε := 8*n*exp (-16*√n)
    let cost := X.card * (((PermExit1P3.G n:ℝ)+center n)*midCount n/(layer n (cut n))^2 +
      8*midCount n/layer n (cut n)+β)
    b.Xi D₁ ≤ -endCost X b + cutCost X b + β*R ∧
    eta n ≤ exp (-12*√n) ∧ eta n * t.Astar ≤ t.E/2 ∧
    b.Xi A - b.Xi D₁ ≤ -t.E + ε*R ∧
    (β+ε)*R ≤ eta n * (t.Astar + q r b/d n) ∧
    cutCost X b + ∑ arm : Bool, b.c X (endW n arm)/d n ≤ cost ∧
    cost ≤ decay n * X.card ∧
    -endCost X b - b.sigma ≤ -(X.card:ℝ) + min (b.c X (n/2)) (b.c X (endW n true))/d n ∧
    b.Xi A - b.sigma ≤ -t.P₀ + eta n * (q r b/d n) := by
  intro b r X D₁ A t R β ε cost
  have tall := Passage.tall hn
  have c := tall.entropy
  have mk : t.Marked := Arrange.marked L h o c.boards ht nz (Passage.large hn)
  have band := Passage.sum_passage L h tall.window o t (Arrange.gain L h o tall.window.n3)
  have head : b.Xi D₁ ≤ -endCost X b + cutCost X b + β*R := equation28 L h univ tall
  have half : eta n * t.Astar ≤ t.E/2 := by
    have a := (mul_le_mul_of_nonneg_right c.transfer.2.1 t.nonneg.2.2.2).trans mk.exponential
    linarith only [a]
  have hp : primary n ≤ n := by simp [primary,endW]; omega
  have gap : 0 ≤ R := div_nonneg
    (sub_nonneg.mpr (b.contact D₁ (subset_univ _) _ hp).2) (by unfold d; positivity)
  have hard : b.Xi A - b.Xi D₁ ≤ -t.E + ε*R :=
    (t.chargeBand tall.window band).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right c.outside gap))
  have combined : (β+ε)*R ≤ eta n * (t.Astar + q r b/d n) := by
    rw [eta, mul_assoc]
    exact mul_le_mul (add_le_add (c.early.1.trans c.early.2) le_rfl) mk.before gap
      (by positivity)
  have costs : cutCost X b + ∑ arm : Bool, b.c X (endW n arm)/d n ≤ cost ∧
      cost ≤ decay n * X.card := equation29 L h univ tall
  have central : -endCost X b - b.sigma ≤
      -(X.card:ℝ) + min (b.c X (n/2)) (b.c X (endW n true))/d n :=
    centralMin L h univ (Direct.as_polynomials ht) (fun i _ => nw i) X (filter_subset ..)
  refine ⟨head,c.transfer.1,half,hard,combined,costs.1,costs.2,central,?_⟩
  have weaker : min (b.c X (n/2)) (b.c X (endW n true))/d n ≤
      ∑ arm : Bool, b.c X (endW n arm)/d n := by
    rw [Fintype.sum_bool]
    have hd : 0 ≤ d n := by unfold d; positivity
    exact (div_le_div_of_nonneg_right (min_le_left _ _) hd).trans
      (le_add_of_nonneg_left (div_nonneg
        (b.contact X (subset_univ _) _ (by simp [endW] : endW n true ≤ n)).1 hd))
  change b.Xi A - b.sigma ≤ -((1-decay n)*X.card + t.E/2) + eta n * (q r b/d n)
  linarith only [head,half,hard,combined,costs.1,costs.2,central,weaker]

end Paper1.ScalarBand
