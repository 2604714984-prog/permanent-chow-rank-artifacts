module

public import PermExit1P2.Product
public import PermExit1P2.Selection

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

theorem bernLinear (S : Finset (Fin n)) (p a b : ℝ) (f g : Flags n → ℝ) :
    bernOver S p (fun X => a*f X+b*g X) = a*bernOver S p f + b*bernOver S p g := by
  rw [bernAdd]
  unfold bernOver
  rw [mul_sum,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro _ _ <;> ring

theorem bernUnion (S : Finset (Fin n)) (p y : ℝ) (F : Flags n → ℝ) :
    bernOver S p (fun X => bernOver S y (fun Y => F (X ∪ Y))) =
      bernOver S (p+(1-p)*y) F := by
  induction S using Finset.induction_on generalizing F with
  | empty => simp [bernOver]
  | @insert i S hi ih =>
    rw [bernInsert hi,bernInsert hi]
    simp only [bernInsert hi,union_insert,insert_union,insert_idem]
    rw [bernLinear,bernLinear,ih,ih (fun T => F (insert i T))]
    ring

theorem forcedMono (L : Parent K n) {R V : Flags n} (h : R ⊆ V)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    forcedMean L R p ≤ forcedMean L V p := by
  have h₀ := hp.1
  have h₁ := sub_nonneg.mpr hp.2
  exact sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
    (nullityMono L (union_subset_union h (Subset.refl T))) (by unfold bernWeight;positivity)

variable {src : P2NumericInterface} {e : EndPlan src}

def Good (r : TreeScale n e) (L : Parent K n) (Q ξ : Flags n) :=
  forcedMean L (Q ∪ ξ) r.rates.ρ ≤ r.rates.stop

theorem averageForced (r : TreeScale n e) (L : Parent K n)
    (mean : forcedMean L ∅ r.rates.rate ≤ r.raised.error)
    (Q : Flags n) (hQ : Q.card ≤ 2^r.opening.data.T-1) :
    bernOver univ e.span.rate (fun ξ => forcedMean L (Q ∪ ξ) r.rates.ρ) ≤
      r.raised.error * (r.rates.rate^(2^r.opening.data.T-1:ℕ))⁻¹ := by
  let G := fun T => nullity L (Q ∪ T)
  let z := e.span.rate+(1-e.span.rate)*r.rates.ρ
  have h : ∀ R, forcedMean L R r.rates.ρ =
      bernOver univ r.rates.ρ (fun T => nullity L (R ∪ T)) := by
    intro R
    simp [bernOver,forcedMean,bernWeight]
  simp only [h,union_assoc]
  rw [bernUnion _ _ _ G]
  have g : ∀ i T, G T ≤ G (insert i T) := by
    intro i T
    unfold G
    rw [union_insert]
    exact nullityInsert _ _ _
  have a := e.order.2.1
  have b : 0 ≤ z := by unfold z;linarith [r.order.2.1]
  have u : r.rates.rate ≤ 1 := by linarith [r.order.2.2.2.1]
  have hx : 0 < r.rates.rate := r.raised.order.1
  have h₁ := sub_nonneg.mpr u
  have p : 0 ≤ r.raised.error := (show 0 ≤ forcedMean L ∅ r.rates.rate from
    sum_nonneg fun T _ => mul_nonneg (by unfold bernWeight;positivity) (nullityNonneg _ _)).trans mean
  have f := bernRateMono univ G g b r.order.2.2.1.le u
  have v : bernOver univ r.rates.rate G = forcedMean L Q r.rates.rate := by
    simp [bernOver,forcedMean,bernWeight,G]
  apply (f.trans_eq v).trans
  apply (sampleForced r.raised L mean Q).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (by positivity) (pow_le_pow_of_le_one hx.le u hQ)) p

open scoped Classical in
def badMass (r : TreeScale n e) (L : Parent K n) (Q : Flags n) :=
  ∑ ξ : Flags n with ¬ Good r L Q ξ, bernWeight e.span.rate ξ

theorem badMassBound (r : TreeScale n e) (L : Parent K n)
    (mean : forcedMean L ∅ r.rates.rate ≤ r.raised.error)
    (Q : Flags n) (hQ : Q.card ≤ 2^r.opening.data.T-1) :
    badMass r L Q ≤ r.bad := by
  classical
  have hp : 0 < e.span.rate := by linarith [e.order.2.1]
  have hu : 0 ≤ 1-e.span.rate := by linarith [e.order.2.2.1]
  have p := r.rateRange.1
  have u := sub_nonneg.mpr r.rateRange.2.le
  have h := averageForced r L mean Q hQ
  simp only [bernOver, powerset_univ,card_univ,Fintype.card_fin] at h
  rw [TreeScale.bad,le_div_iff₀ (by unfold RaisedRates.stop;positivity),badMass,sum_mul,sum_filter]
  apply le_trans _ h
  refine sum_le_sum fun ξ _ => ?_
  unfold bernWeight
  split
  · next a => exact mul_le_mul_of_nonneg_left (le_of_not_ge a) (by positivity)
  · exact mul_nonneg (by positivity) (sum_nonneg fun _ _ =>
      mul_nonneg (by unfold bernWeight;positivity) (nullityNonneg _ _))

variable {s : ℕ}
def openingUnion (L : Parent K n) (cfg : TreeConfig n) :
    ℕ → Cursor K n s → Flags n
  | 0, _ => ∅
  | t+1, v => if h : v.free.Nonempty then
      insert (v.choose h) (openingUnion L cfg t (v.next L cfg ∅ (fun _ => true)) ∪
        openingUnion L cfg t (v.next L cfg ∅ (fun _ => false))) else ∅

theorem openingSize (L : Parent K n) (cfg : TreeConfig n) (t : ℕ) (v : Cursor K n s) :
    (openingUnion L cfg t v).card ≤ 2^t-1 := by
  induction t generalizing v with
  | zero => simp [openingUnion]
  | succ t ih =>
    rw [openingUnion,pow_succ]
    split
    · next h =>
      apply (card_insert_le _ _).trans
      apply (Nat.add_le_add_right (card_union_le _ _) 1).trans
      have a : 0 < 2^t := by positivity

      have b := ih (v.next L cfg ∅ (fun _ => true))
      have c := ih (v.next L cfg ∅ (fun _ => false))
      omega
    · simp
