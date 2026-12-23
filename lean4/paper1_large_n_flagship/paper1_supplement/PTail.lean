import PTailMaps

/-! Equation (32). The same scalar appears on both sides of the switch
and in the budget of (31). These estimates do not require an upper bound
on the family size, a cover theorem, or any rigidity hypothesis. -/
noncomputable section
namespace Paper1.Tail
open PermExit1 PermExit1.F4_0 Perm86.Merge.W PermExit1P3 PermExit1P3.Book
open Finset Module LinearMap
open scoped Classical

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1800
universe u v
variable {K : Type u} [Field K] [CharZero K] {ι : Type v} [Fintype ι] {n : ℕ}
variable {L : ι → Parent K n} {w : ι → K} {C V : Finset ι}

/-- Obtain full contact and the middle radical estimate directly from
the table and the nondegenerate weighted pairing. -/
theorem pairing (hn : 2 ≤ n) (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0) :
    (ledger L hn univ).Pairing := by
  constructor
  · intro j hj
    have zero : F4_0.loss L hn univ j hj = 0 := by
      rw [loss_zero]
      intro x hx
      rw [IP,mem_Ann,← show PermExit1.eval w L = target K n from ht]
      simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul]
      exact sum_eq_zero fun i hi => by rw [(mem_IF L univ j hj x).mp hx i hi,smul_zero]
    have v := (balanceRanks L hn univ j hj).2
    rw [zero,zero_add] at v
    rw [cost L hn _ hj,v,layer,Nat.cast_pow]
  · have v := Perm86.Merge.W.complement L hn w nw ht (Nat.div_le_self n 2)
    rw [zVal L hn _ (Nat.div_le_self n 2),zVal L hn _ (show endW n true ≤ n by simp [endW])]
    have k : (zRank L hn univ (n/2) (by omega) : ℝ) +
        zRank L hn univ (n-n/2) (Nat.sub_le n _) ≤
        (∑ i, (Htrue (L i) (n/2) (by omega) : ℝ)) + (n.choose (n/2) : ℝ)^2 := by
      exact_mod_cast v
    rw [le_sub_iff_add_le,sub_add_eq_add_sub,sub_le_iff_le_add]
    exact k

variable (b : Book n (univ : Finset ι))

/-- Only the two list masses are needed for the first comparison. -/
theorem sum_gap (hn : 3 ≤ n) (C : Finset ι) :
    b.remaining C ≤ ((PermExit1P3.G n : ℝ)-d n) *
      (b.gap C (primary n)/(layer n (primary n))^2) := by
  let R := b.gap C (primary n)/(layer n (primary n))^2
  have a (i : Bool) : b.scalar C i ≤ R*armSum n i (layer n) := by
    unfold scalar armSum
    rw [mul_sum]
    exact sum_le_sum (fun j hj => b.normalizedGap C (subset_univ _)
      (sourceLimit i j hj) (primary_bound n))
  have m : (PermExit1P3.G n : ℝ)-d n = both n (layer n) := by
    linarith [show both n (layer n)+d n=PermExit1P3.G n from (massW n hn).2.2]
  rw [m,mul_comm,both,mul_add]
  exact add_le_add (a false) (a true)

def amount (C V : Finset ι) (P₀ : ℝ) :=
  b.remaining C-P₀-b.T V/d n-b.kappa C false/d n-
    (1-2*power4 n)*(b.kappa C true/d n)

structure Chain (C V : Finset ι) : Prop where
  strictTail : b.StrictTail C V
  cutStep : ((PermExit1P3.G n : ℝ)-d n)*(b.c V (n/2+2)/(layer n (n/2+2))^2) ≤
    ((PermExit1P3.G n : ℝ)-d n)*(b.c V (cut n)/(layer n (cut n))^2)
  widthStep : ((PermExit1P3.G n : ℝ)-d n)*(b.c V (cut n)/(layer n (cut n))^2) ≤
    (TailCoeff n (center n) : ℝ)*V.card
  positiveTail : V.Nonempty → b.remaining C < b.T V/d n
  emptyTail : V = ∅ → b.remaining C = 0 ∧ b.T V/d n = 0
  budget : ∀ P₀ : ℝ, 0 ≤ P₀ → amount b C V P₀ ≤ 0

theorem chain (hn : 3 ≤ n) (small : (TailCoeff n (center n) : ℝ) < 1/2)
    (pair : b.Pairing) (a : b.TailInput C V) : Chain b C V := by
  have hd : 0 < d n := by unfold d; exact_mod_cast (massW n hn).1
  have hg : 0 ≤ (PermExit1P3.G n : ℝ)-d n :=
    sub_nonneg.mpr (by unfold d; exact_mod_cast (massW n hn).2.1)
  have step : layer n (n/2+2) = layer n (primary n) := by
    rw [← complement_degree hn,layer,layer,Nat.choose_symm (primary_bound n)]
  have first := sum_gap b hn C
  have second := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right a.switch (sq_nonneg (layer n (primary n)))) hg
  have third := mul_le_mul_of_nonneg_left
    (b.contactDelete V (subset_univ _) (cut n) (n/2+2) (by unfold cut; omega) (by omega)) hg
  have fourth := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right a.width (sq_nonneg (layer n (cut n)))) hg
  have last : ((PermExit1P3.G n : ℝ)-d n)*(b.c V (cut n)/(layer n (cut n))^2) ≤
      (TailCoeff n (center n) : ℝ)*V.card := by
    apply fourth.trans_eq
    unfold TailCoeff layer d
    push_cast
    ring
  have second' : ((PermExit1P3.G n : ℝ)-d n)*(b.gap C (primary n)/(layer n (primary n))^2) ≤
      ((PermExit1P3.G n : ℝ)-d n)*(b.c V (n/2+2)/(layer n (n/2+2))^2) := by
    rw [step]
    exact second
  have bound := first.trans (second'.trans (third.trans last))
  have height : d n*V.card/2 ≤ b.T V := by
    have h := sum_le_sum (s := V) (f := fun _ => d n/2) (g := fun i => d n-b.H i)
      (fun i hi => by linarith [a.height i hi])
    rw [sum_const,nsmul_eq_mul] at h
    change _ ≤ ∑ i ∈ V, (d n-b.H i)
    linarith
  have height' : (V.card:ℝ)/2 ≤ b.T V/d n := (le_div_iff₀ hd).mpr (by linarith)
  have empty (hv : V = ∅) : b.remaining C = 0 := by
    have hs := a.complement.2
    rw [hv,union_empty] at hs
    exact (congrArg b.remaining hs).trans (b.emptyGap pair)
  refine ⟨⟨first,second',bound,small,height,empty⟩,third,last,?_,?_,?_⟩
  · intro hv
    have hp : (0:ℝ) < V.card := by exact_mod_cast card_pos.mpr hv
    linarith only [bound,height',mul_lt_mul_of_pos_right small hp]
  · intro hv
    exact ⟨empty hv,by simp [hv,Book.T]⟩
  · intro P₀ hp
    have k (i : Bool) : 0 ≤ b.kappa C i/d n := div_nonneg
      (sub_nonneg.mpr (b.mono C univ (subset_univ _) (Subset.refl _) (endW n i)
        (by unfold endW; split <;> omega))) hd.le
    have factor : 0 ≤ 1-2*power4 n := by linarith [(heightPowers hn).2.1]
    unfold amount
    linarith only [hp,bound,height',k false,mul_nonneg factor (k true),
      mul_le_mul_of_nonneg_right small.le (Nat.cast_nonneg (α:=ℝ) V.card)]

/-- Equation (32), including the budget sign, for every physical table
and partition at every order satisfying the scalar coefficient test. -/
theorem strict_tail (hn : 3 ≤ n) (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0)
    (split : Disjoint C V ∧ C ∪ V = univ)
    (narrow : ∀ i ∈ V, width (L i) (by omega) ≤ n/2)
    (small : TailCoeff n (center n) < 1/2) :
    Chain (ledger L (by omega) univ) C V := by
  have hs := (Rat.cast_lt (K:=ℝ)).mpr small
  push_cast at hs
  exact chain _ hn hs (pairing (by omega) ht nw) (input hn ht split narrow)

/-- The coefficient alone has the explicit sufficient cutoff 60000. -/
theorem strict_tail_large (hn : 60000 ≤ n) (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0)
    (split : Disjoint C V ∧ C ∪ V = univ)
    (narrow : ∀ i ∈ V, width (L i) (by omega) ≤ n/2) :
    Chain (ledger L (by omega) univ) C V :=
  strict_tail (by omega) ht nw split narrow (strictC11 n hn).1

/-- In the scalar ordering the tail is precisely the width filter.
The preceding marked estimate supplies nonnegativity of P₀. -/
theorem ordered_budget (hn : 3 ≤ n) (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0)
    (small : TailCoeff n (center n) < 1/2)
    {o : Split44 (reads L (by omega)) univ}
    (t : Transport o (ledger L (by omega) univ)) (marked : t.Marked) :
    t.budget ≤ 0 := by
  let r := reads L (by omega)
  have s := (Split44.pieces r univ hn).2.2.2
  have c := strict_tail hn ht nw s (fun _ hi => (mem_filter.mp hi).2) small
  have e := (mul_nonneg (Real.exp_pos _).le t.nonneg.2.2.2).trans marked.exponential
  exact c.budget t.P₀ (add_nonneg
    (mul_nonneg (Transport.decayStrict hn).le (by positivity)) (div_nonneg e (by norm_num)))

end Paper1.Tail
