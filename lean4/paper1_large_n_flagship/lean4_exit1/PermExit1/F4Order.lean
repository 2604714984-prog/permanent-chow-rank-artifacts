module

public import PermExit1.F4Budget
public import PermExit1.F4_0

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

structure Ends (n : ℕ) where
  r : ℕ
  h : ℕ
  p : ℕ
  l : ℕ
  half : r = n / 2
  sum : r + h = n
  step : p + 2 = h
  dual : p + l = n
  p2 : 2 ≤ p
  hn : h ≤ n
  l2 : 2 ≤ l
  room : p + 2 ≤ l + 1

theorem Ends.rn (e : Ends n) : e.r ≤ n := by have := e.sum; omega
theorem Ends.pn (e : Ends n) : e.p ≤ n := by have := e.dual; omega
def Ends.endAt (e : Ends n) : ArmW → ℕ
  | .minus => e.r
  | .plus => e.h

def Ordered (π : IndexOrder ι) (D H B : Finset ι) : Prop :=
  ∃ a b, a ≤ b ∧ b ≤ π.m ∧ ∀ i : Fin π.m,
    (π.enum i ∈ D ↔ i.val < a) ∧ (π.enum i ∈ H ↔ a ≤ i.val ∧ i.val < b) ∧
      (π.enum i ∈ B ↔ b ≤ i.val)

def predSet (π : IndexOrder ι) (i : ι) : Finset ι := by
  classical
  exact π.before (π.enum.symm i)

def height (L : ι → Parent K n) (e : Ends n) (D : Finset ι) : ℚ :=
  ∑ i ∈ D, ((n.choose e.r : ℚ) - Htrue (L i) e.r e.rn)

def Xi (L : ι → Parent K n) (hn : 2 ≤ n) (e : Ends n) (D : Finset ι) :=
  sumArm (density L hn D) e.r + sumArm (density L hn D) e.h -
    (endCost L hn D e.r e.rn + endCost L hn D e.h e.hn + height L e D / n.choose e.r)

def slack (L : ι → Parent K n) (hn : 2 ≤ n) (e : Ends n) (M : Finset ι) : ℚ :=
  ((∑ i ∈ M, (Htrue (L i) e.r e.rn : ℚ)) + (n.choose e.r : ℚ)^2 -
    zRank L hn M e.r e.rn - zRank L hn M e.h e.hn) / n.choose e.r

variable [Fintype ι]

structure WOrder (w : ι → K) (L : ι → Parent K n) (n3 : 3 ≤ n) (D H B : Finset ι) where
  enum : IndexOrder ι
  partition : Ordered enum D H B
  sizes : Ends n
  ht : TrueTable w L
  len : Fintype.card ι = G n
  nz : ∀ i, w i ≠ 0 ∧ term (L i) ≠ 0
  ind : LinearIndependent K (term ∘ L)
  all : ∀ i, i ∈ D ↔ FullAt (L i) (by omega)
  hit : loss L (by omega) D sizes.p sizes.pn = 0
  high : ∀ i ∈ H, vInc L (by omega) (predSet enum i) i sizes.p sizes.pn = n.choose sizes.p
  low : ∀ i ∈ B, vInc L (by omega) (predSet enum i) i sizes.p sizes.pn = 0 ∧
    bInc L (by omega) (predSet enum i) i sizes.h sizes.hn = 0
  acct : Xi L (by omega) sizes univ = slack L (by omega) sizes univ ∧
    0 ≤ slack L (by omega) sizes univ ∧
    sumArm (fun j => n.choose j) sizes.r + sumArm (fun j => n.choose j) sizes.h +
      n.choose sizes.r = G n
  inc : ∀ j, j ≤ sizes.p → ∀ hj : j ≤ n, Pspace K n j hj ≤ Z L univ j hj

namespace W
variable [CharZero K] {w : ι → K} {L : ι → Parent K n} {n3 : 3 ≤ n} {D H B : Finset ι}

omit [Fintype ι] in
theorem cost_mono (hn : 2 ≤ n) {E : Finset ι} (h : D ⊆ E) (j : ℕ) (hj : j ≤ n) :
    endCost L hn D j hj ≤ endCost L hn E j hj := by
  have he := Submodule.finrank_mono (inf_le_inf_left (IP K n j hj) (if_anti L D j hj h))
  have ha := k_add L hn D j hj
  have hb := k_add L hn E j hj
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

theorem everyArrow (f3 : DoubleShadow n) (ord : WOrder w L n3 D H B)
    (eq : ∀ j, j ≤ ord.sizes.p → ∀ hj : j ≤ n, Z L univ j hj = Z L D j hj) :
    Span L n3 D ∧ Pspace K n 2 (by omega) ≤ Z L D 2 (by omega) ∧
    ∀ a : ArmW, ∀ j, Source (ord.sizes.endAt a) j → ∀ hj : j+2 ≤ n, First L n3 D j hj := by
  let e := ord.sizes
  have hn : 2 ≤ n := by omega
  have full : Full L n3 D := fun i hi => (ord.all i).mp hi
  have hinc (j) (h : j ≤ e.p) (hj : j ≤ n) : Pspace K n j hj ≤ Z L D j hj :=
    (ord.inc j h hj).trans (eq j h hj).le
  have hs := hinc 1 (by have := e.p2;omega) (by omega)
  rw [p_one,top_le_iff] at hs
  refine ⟨hs,hinc 2 e.p2 _,?_⟩
  have heq (j) (hj : j ≤ e.p) : density L hn univ j = density L hn D j := by
    have hjn := hj.trans e.pn
    have ha := (balanceRanks L hn D j hjn).2
    have hb := (balanceRanks L hn univ j hjn).2
    have h₁ := (loss_zero L hn D j hjn).mpr ((polar_inc L D j hjn).mp (hinc j hj _))
    have h₂ := (loss_zero L hn univ j hjn).mpr ((polar_inc L univ j hjn).mp (ord.inc j hj _))
    rw [density,density,dite_eq_left hjn,dite_eq_left hjn]
    congr 2
    omega
  have arm (a : ℕ) (ha : a ≤ e.h) :
      sumArm (density L hn univ) a = sumArm (density L hn D) a := by
    induction a using Nat.twoStepInduction with
    | zero | one => rfl
    | more j ih _ => rw [sumArm,sumArm,ih (by omega),heq j (by have := e.step; omega)]
  have ht : 0 ≤ height L e univ / n.choose e.r := by
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    have h := (Htrue_add_inner (L i) e.r e.rn).le.trans (Submodule.finrank_le _)
    rw [layer_finrank] at h
    exact Nat.cast_le.mpr (by omega)
  have hx : 0 ≤ Xi L hn e univ := ord.acct.2.1.trans ord.acct.1.ge
  rw [Xi,arm e.r (by have := e.sum;have := e.half;omega),arm e.h le_rfl] at hx
  have hr := cost_mono (L := L) hn (subset_univ D) _ e.rn
  have hh := cost_mono (L := L) hn (subset_univ D) _ e.hn
  obtain ⟨h₁,h₂⟩ := arm_bound f3 L n3 D full _ e.rn
  obtain ⟨h₃,h₄⟩ := arm_bound f3 L n3 D full _ e.hn
  intro a
  cases a with
  | minus => exact h₂ (by linarith)
  | plus => exact h₄ (by linarith)

omit [Fintype ι] in
theorem evenSource (nz : ∀ i t, L i t ≠ 0) (full : Full L n3 D) (ne : D ≠ ∅)
    (first : First L n3 D 0 (by omega)) :
    kRank L (by omega) D 2 (by omega) = n.choose 2 ∧ Same L n3 D :=
  F4_0.zeroSource L D n3 nz full ne first

end W
end PermExit1.F4_W
