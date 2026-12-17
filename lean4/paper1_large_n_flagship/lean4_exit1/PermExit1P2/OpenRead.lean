module

public import PermExit1P2.OpenSite
public import PermExit1P2.Opening
public import PermExit1P2.Assembly

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {B : StrictMax A} {v : Cursor K n A.s}
    {z : EndPlan src} {q : SelectScale n z} {η : Flags n} {t : ℕ}
    {tree : ReadTree A B q.tree.config}

theorem openingRead (cols : ColumnLaws I L)
    (hv : (tree.flow η).reached t v) (ht : t < q.tree.opening.data.T) :
    ∃ h : v.free.Nonempty, (tree.flow η).act v = .read (v.choose h) := by
  obtain ⟨hc,hl,f⟩ := tree.timeInfo hv (by unfold TreeScale.T;omega)
  have mean := ((part2_1 A q.tree.raised cols).2.2 B.small).2.2.1
  have live : forcedMean L v.R q.tree.config.rates.ρ ≤ q.tree.config.rates.stop :=
    q.allOpen L mean v.R (le_trans (by omega : v.R.card ≤ q.tree.opening.data.T) (expOpen _))
  have g : v.clock < q.tree.config.opening := by rw [hc];exact ht
  have u : v.clock < q.tree.config.opening+trialLimit n := by omega
  refine ⟨f,?_⟩
  change v.decideAction L q.tree.config η = _
  simp only [Cursor.decideAction,u,live,and_self,ite_true,f,dite_true,g,true_or]

theorem noSkips (cols : ColumnLaws I L)
    (hv : (tree.flow η).reached t v) (ht : t ≤ q.tree.opening.data.T) : v.skips = ∅ := by
  induction t generalizing v with
  | zero => rw [Flow.reached] at hv;rw [hv];rfl
  | succ t ih =>
    obtain ⟨y,a,hy,rfl⟩ := hv
    obtain ⟨g,h⟩ := openingRead cols hy ht
    unfold Flow.child
    rw [nextRead y _ _ _ _ (y.strategy g).1 h]
    exact ih (v:=y) hy (by omega)

omit [CharZero K] in
theorem nearOpening (a : OpeningScale n z) (h : window n s) {v : Cursor K n s}
    (hl : v.R.card ≤ a.data.T) (hz : v.hits.card ≤ s) :
    |(v.occupation:ℝ)-v.m/2| ≤ sam/2*v.m/32 := by
  have u : (v.m:ℝ)+v.R.card=n := by exact_mod_cast v.remaining
  have k : (v.occupation:ℝ)+v.hits.card=s := by exact_mod_cast Nat.sub_add_cancel hz
  have l : (v.R.card:ℝ) ≤ a.data.T := by exact_mod_cast hl
  have b : (v.hits.card:ℝ) ≤ v.R.card := by exact_mod_cast card_le_card v.subset
  have r := mul_le_mul_of_nonneg_left l Tiny.rate.1.le
  have y := Nat.cast_nonneg (α:=ℝ) v.hits.card
  obtain ⟨k₁,k₂⟩ := abs_le.mp h
  have f := a.room
  have d := congrArg (fun x => sam*x) u
  apply abs_le.mpr
  constructor <;> linarith
