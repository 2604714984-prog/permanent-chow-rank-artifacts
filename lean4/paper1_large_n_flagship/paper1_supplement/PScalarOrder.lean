import PermExit1.F4Exclude
import PermExit1.MergePair
import PermExit1P3.Mass

/-!
Paper 1, Lemmas 62 and 63 following (33). The order after removing the
three empty classes consists of D, the high positions H, and the low
positions B. Neither H nor B is assumed empty. The input to these
implications is the conclusion of Lemma 61, proved in PDirectOrder.
-/

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
noncomputable section
namespace Paper1.ScalarOrder

open Finset PermExit1 PermExit1.F4_0 PermExit1.F4_W
open PermExit1P3 (primary endW sources sourcesStep complementaryMass)
open scoped Classical
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
  {w : ι → K} {L : ι → Parent K n} {π : IndexOrder ι} {D H B : Finset ι}

theorem large (p5 : 5 ≤ primary n) : 3 ≤ n := by
  simp [primary, endW] at p5
  omega

def sizes (p5 : 5 ≤ primary n) : Ends n :=
  ⟨n/2, n-n/2, primary n, n/2+2, rfl, by omega,
    by simp [primary, endW] at *; omega, by simp [primary, endW] at *; omega,
    by omega, by omega, by omega, by simp [primary, endW]; omega⟩

/-- Ordinary evaluations on the original factors. The block order and
the two directions of the test for D are from the partition. The final
three fields are exactly the assertions in (33). -/
structure AfterVanishing (L : ι → Parent K n) (p5 : 5 ≤ primary n)
    (π : IndexOrder ι) (D H B : Finset ι) : Prop where
  blocks : Ordered π D H B
  full : ∀ i, i ∈ D ↔ FullAt (L i) ((show 2 ≤ 3 by decide).trans (large p5))
  hit : loss L ((show 2 ≤ 3 by decide).trans (large p5)) D (primary n) (sizes p5).pn = 0
  high : ∀ i ∈ H, vInc L ((show 2 ≤ 3 by decide).trans (large p5))
    (predSet π i) i (primary n) (sizes p5).pn = n.choose (primary n)
  low : ∀ i ∈ B, vInc L ((show 2 ≤ 3 by decide).trans (large p5))
    (predSet π i) i (primary n) (sizes p5).pn = 0 ∧
    bInc L ((show 2 ≤ 3 by decide).trans (large p5))
      (predSet π i) i (n-n/2) (sizes p5).hn = 0

variable [Fintype ι]

/-- Only minimality among subfamilies of these same products is needed.
The coefficients of a surviving subfamily may change. -/
def Irredundant (L : ι → Parent K n) : Prop :=
  ∀ (S : Finset ι) (c : ι → K), (∑ i ∈ S, c i • term (L i)) = target K n →
    Fintype.card ι ≤ S.card

theorem irredundant_of_shortest
    (shortest : ∀ m (c : Fin m → K) (P : Fin m → Parent K n),
      TrueTable c P → Fintype.card ι ≤ m) : Irredundant L := by
  intro S c eq
  let e := (Fintype.equivFin S).symm
  have hs : TrueTable (fun j => c (e j)) (fun j => L (e j)) := by
    change (∑ j, c (e j) • term (L (e j))) = target K n
    rw [Equiv.sum_comp e (fun i : S => c i • term (L i)),
      ← sum_subtype S (fun _ => Iff.rfl) (fun i => c i • term (L i))]
    exact eq
  simpa only [Fintype.card_coe] using shortest _ _ _ hs

private theorem eliminate {V : Type*} [AddCommGroup V] [Module K V] (x : ι → V)
    (g : ι → K) (hg : (∑ i, g i • x i) = 0) (a : K) :
    (∑ i, (w i - a * g i) • x i) = ∑ i, w i • x i := by
  simp only [sub_smul, mul_smul, sum_sub_distrib, ← smul_sum, hg, smul_zero, sub_zero]

theorem support (ht : TrueTable w L) (minimal : Irredundant L) :
    (∀ i, w i ≠ 0 ∧ term (L i) ≠ 0) ∧ LinearIndependent K (term ∘ L) := by
  have needed (c : ι → K) (e : (∑ i, c i • term (L i)) = target K n) (i : ι) :
      c i • term (L i) ≠ 0 := by
    intro h
    rw [← sum_erase_add _ _ (mem_univ i), h, add_zero] at e
    have lt := card_erase_lt_of_mem (mem_univ i)
    rw [card_univ] at lt
    exact (not_le.mpr lt) (minimal _ c e)
  refine ⟨fun i => ⟨fun h => needed w ht i (by rw [h, zero_smul]),
    fun h => needed w ht i (by rw [h, smul_zero])⟩, Fintype.linearIndependent_iff.mpr ?_⟩
  intro g hg i
  by_contra hi
  let c := fun j => w j - w i / g i * g j
  change (∑ j, g j • term (L j)) = 0 at hg
  have hw : (∑ j, w j • term (L j)) = target K n := ht
  have eq : (∑ j, c j • term (L j)) = target K n := by
    exact (eliminate (w := w) (term ∘ L) g hg (w i / g i)).trans hw
  exact needed c eq i (by rw [show c i = 0 by unfold c; rw [div_mul_cancel₀ _ hi, sub_self], zero_smul])

/-- Equivalently, the two facts already established at the beginning
of the equality section suffice, with no rank inequality as an input. -/
theorem irredundant_iff (ht : TrueTable w L) :
    Irredundant L ↔ (∀ i, w i ≠ 0) ∧ LinearIndependent K (term ∘ L) := by
  refine ⟨fun h => ⟨fun i => ((support ht h).1 i).1, (support ht h).2⟩, ?_⟩
  rintro ⟨nw,li⟩ S c eq
  let d := fun i => if i ∈ S then c i else 0
  have e : (∑ i, d i • term (L i)) = target K n := by
    simpa only [d, ite_smul, zero_smul, ← sum_filter, filter_mem_eq_inter, univ_inter] using
      (show (∑ i ∈ S, c i • term (L i)) = target K n from eq)
  have diff : (∑ i, (w i - d i) • (term ∘ L) i) = 0 := by
    have h : (∑ i, w i • term (L i)) = target K n := ht
    simp only [Function.comp_apply]
    have s (i) : (w i - d i) • term (L i) = w i • term (L i) - d i • term (L i) :=
      sub_smul (w i) (d i) (term (L i))
    rw [sum_congr rfl (fun i _ => s i), sum_sub_distrib, sub_eq_zero]
    exact h.trans e.symm
  rw [← card_univ]
  apply card_le_card
  intro i _
  by_contra hi
  have eqi := Fintype.linearIndependent_iff.mp li _ diff i
  exact nw i (by simpa [d,hi] using eqi)

private theorem massArm (n l : ℕ) : sumArm (fun j => n.choose j) l =
    ((∑ j ∈ sources l, n.choose j : ℕ) : ℚ) := by
  induction l using Nat.twoStepInduction with
  | zero => simp [sumArm, sources]
  | one => simp [sumArm, show sources 1 = ∅ by decide]
  | more l ih _ =>
    rw [sumArm, ih, sourcesStep, sum_insert (by simp [sources]), Nat.cast_add, add_comm]

private theorem mass (e : Ends n) :
    sumArm (fun j => n.choose j) e.r + sumArm (fun j => n.choose j) e.h +
      n.choose e.r = (G n : ℚ) := by
  have := e.step
  have := e.p2
  have := e.sum
  have := e.half
  have m := complementaryMass (n-1) e.r e.h (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at m
  rw [massArm, massArm, G]
  exact_mod_cast m

variable [CharZero K]

theorem inclusion (ht : TrueTable w L) (j : ℕ) (hj : j ≤ n) :
    Pspace K n j hj ≤ Z L univ j hj := by
  apply (polar_inc L univ j hj).mpr
  intro x hx
  rw [IP, mem_Ann, ← show PermExit1.eval w L = target K n from ht]
  simp only [PermExit1.eval, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul]
  exact sum_eq_zero fun i hi => by rw [(mem_IF L univ j hj x).mp hx i hi, smul_zero]

/-- The ordinary complementary pairing and the exact accounting identity
at equality. Both endpoints are charged even if their degrees agree. -/
theorem account (ht : TrueTable w L) (nw : ∀ i, w i ≠ 0)
    (len : Fintype.card ι = G n) (hn : 2 ≤ n) (e : Ends n) :
    Xi L hn e univ = slack L hn e univ ∧ 0 ≤ slack L hn e univ ∧
    sumArm (fun j => n.choose j) e.r + sumArm (fun j => n.choose j) e.h +
      n.choose e.r = (G n : ℚ) := by
  have cc (j : ℕ) (hj : j ≤ n) : contactRank L hn univ j hj = (n.choose j)^2 := by
    have v := (balanceRanks L hn univ j hj).2
    rw [(loss_zero L hn univ j hj).mpr ((polar_inc L univ j hj).mp (inclusion ht j hj)),
      zero_add] at v
    exact v
  have fill (l : ℕ) (hl : l ≤ n) :
      sumArm (density L hn univ) l = sumArm (fun j => n.choose j) l := by
    induction l using Nat.twoStepInduction with
    | zero | one => rfl
    | more j ih _ =>
      have hj : j ≤ n := by omega
      rw [sumArm, sumArm, ih hj, density, dite_eq_left hj, cc j hj, Nat.cast_pow]
      have hp : (n.choose j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
      field_simp
  have ne : (n.choose e.r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos e.rn).ne'
  have same : n.choose e.h = n.choose e.r := Nat.choose_symm_of_eq_add (by rw [add_comm, e.sum])
  have he : n-e.r = e.h := by have := e.sum; omega
  have pair := Perm86.Merge.W.complement L hn w nw ht e.rn
  simp only [he] at pair
  refine ⟨?_, div_nonneg ?_ (by positivity), mass e⟩
  · have bound (j : ℕ) (hj : j ≤ n) : (zRank L hn univ j hj : ℚ) =
        kRank L hn univ j hj + (n.choose j : ℚ)^2 := by
      rw [← (balanceRanks L hn univ j hj).1, cc j hj, Nat.cast_add, Nat.cast_pow]
    have htSum : height L e univ = (G n : ℚ) * n.choose e.r -
        ∑ i, (Htrue (L i) e.r e.rn : ℚ) := by
      simp [height, sum_sub_distrib, len]
    rw [Xi, slack, fill _ e.rn, fill _ e.hn,
      eq_sub_of_add_eq (mass e), endCost, endCost, bound _ e.rn, bound _ e.hn, htSum, same]
    field_simp
    ring
  · have a : (zRank L hn univ e.r e.rn : ℚ) + zRank L hn univ e.h e.hn ≤
        (∑ i, (Htrue (L i) e.r e.rn : ℚ)) + (n.choose e.r : ℚ)^2 := by
      exact_mod_cast pair
    linarith

variable {p5 : 5 ≤ primary n}

/-- Assemble the actual order from the preceding facts of the paper.
In particular the accounting and all board inclusions are proved here. -/
def assemble (ht : TrueTable w L) (len : Fintype.card ι = G n)
    (nw : ∀ i, w i ≠ 0) (ind : LinearIndependent K (term ∘ L))
    (van : AfterVanishing L p5 π D H B) : WOrder w L (large p5) D H B where
  enum := π
  partition := van.blocks
  sizes := sizes p5
  ht := ht
  len := len
  nz i := ⟨nw i, ind.ne_zero i⟩
  ind := ind
  all := van.full
  hit := van.hit
  high := van.high
  low := van.low
  acct := account ht nw len _ (sizes p5)
  inc j _ hj := inclusion ht j hj

/-- An isolating operator with the three conditions written separately. -/
def ReadsOnly (L : ι → Parent K n) (p5 : 5 ≤ primary n) (D H : Finset ι) (i : ι)
    (A : Sub (Fin n) (n/2+2)) (a : Op K n (primary n)) : Prop :=
  a ∈ IF L D (primary n) (sizes p5).pn ⊓ IP K n (primary n) (sizes p5).pn ∧
  (∀ k ∈ H, k ≠ i → act a.val (term (L k)).val = 0) ∧
  act a.val (term (L i)).val = (subprod (L i) A.val).val

omit [CharZero K] [Fintype ι] in
private theorem readsOnly_iff (L : ι → Parent K n) (p5 : 5 ≤ primary n) (D H : Finset ι)
    (i : ι) (A : Sub (Fin n) (n/2+2)) (a : Op K n (primary n)) :
    ReadsOnly L p5 D H i A a ↔
      a ∈ IF L (rest D H i) (primary n) (sizes p5).pn ⊓ IP K n (primary n) (sizes p5).pn ∧
      act a.val (term (L i)).val = (subprod (L i) A.val).val := by
  constructor
  · rintro ⟨⟨hd,hp⟩,hz,hg⟩
    refine ⟨⟨(mem_IF L _ _ _ _).mpr ?_,hp⟩,hg⟩
    intro k hk
    rcases mem_union.mp hk with hk|hk
    · exact (mem_IF L D _ _ a).mp hd k hk
    · exact hz k (mem_erase.mp hk).2 (mem_erase.mp hk).1
  · rintro ⟨⟨fr,hp⟩,hg⟩
    refine ⟨⟨if_anti L D _ _ subset_union_left fr,hp⟩,?_,hg⟩
    exact fun k hk ne => (mem_IF L _ _ _ _).mp fr k
      (mem_union_right _ (mem_erase.mpr ⟨ne,hk⟩))

/-- Lemma 62. The scalar is chosen before the set A and before the lift a. -/
theorem isolation (ht : TrueTable w L) (len : Fintype.card ι = G n)
    (minimal : Irredundant L) (van : AfterVanishing L p5 π D H B) (i : ι) (hi : i ∈ H) :
    IndependentUpTo (L i) (n/2+2+1) ∧
    (∀ A : Sub (Fin n) (n/2+2), ∃ a, ReadsOnly L p5 D H i A a) ∧
    ∀ k ∈ B, ∃ t : K, ∀ A : Sub (Fin n) (n/2+2), ∀ a,
      ReadsOnly L p5 D H i A a → act a.val (term (L k)).val = t • (subprod (L i) A.val).val := by
  obtain ⟨nz,ind⟩ := support ht minimal
  let o := assemble ht len (fun j => (nz j).1) ind van
  obtain ⟨li,iso⟩ := W.isolate o hi
  refine ⟨li,?_,?_⟩
  · intro A
    obtain ⟨a,ha⟩ := iso A
    exact ⟨a,(readsOnly_iff L p5 D H i A a).mpr ha⟩
  · intro k hk
    obtain ⟨t,h⟩ := (W.transport o hi hk).2
    refine ⟨t,fun A a ha => ?_⟩
    exact (h A a ((readsOnly_iff L p5 D H i A a).mp ha)).trans (congrArg (t • ·) ha.2.2)

/-- Lemma 63, including the containment for every j from zero to p. -/
theorem incidence (ht : TrueTable w L) (len : Fintype.card ι = G n)
    (minimal : Irredundant L) (van : AfterVanishing L p5 π D H B) :
    H = ∅ ∧ ∀ j ≤ primary n, ∀ hj : j ≤ n,
      Z L univ j hj = Z L D j hj ∧ Pspace K n j hj ≤ Z L D j hj := by
  obtain ⟨nz,ind⟩ := support ht minimal
  let o := assemble ht len (fun j => (nz j).1) ind van
  obtain ⟨empty,eq⟩ := W.noHigh o
  exact ⟨empty,fun j h hj => ⟨eq j h hj,(inclusion ht j hj).trans (eq j h hj).le⟩⟩

end Paper1.ScalarOrder
