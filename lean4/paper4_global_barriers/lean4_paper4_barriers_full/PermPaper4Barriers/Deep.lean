module
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Prod
open Finset

/-! Deep-diagram pruning. We use `N = q+2` so that there are exactly
`q` other parts after fixing an adjacent pair. A shape includes its trailing
zeroes. The Weyl dimensions below are the actual products, over all i < j. -/

namespace PermPaper4Barriers.Deep
@[expose] public section

/-- Source partition with at most N parts. -/
def Shape {N : ℕ} (D : ℕ) (x : Fin N → ℕ) : Prop :=
  Antitone x ∧ ∑ i, x i = D

def Separated {N : ℕ} (L : ℕ) (x : Fin (N+1) → ℕ) : Prop :=
  ∀ i : Fin N, x i.succ + L < x i.castSucc

/-- Length sum of the positive source and negative target under twist det^(-z). -/
def lengths {N : ℕ} (x y : Fin N → ℕ) (z : ℤ) : ℕ :=
  #{i | z < (x i : ℤ)} + #{i | (y i : ℤ) < z}

def boxes {N : ℕ} (x y : Fin N → ℕ) (z : ℤ) : ℕ :=
  (∑ i, ((x i : ℤ) - z).toNat) + ∑ i, (z - (y i : ℤ)).toNat

/-- All twists, using only the upper bound on each Pieri increment.
The length obstruction pairs the positive test at i with the negative
test at i+1. The very first gap suffices for the box obstruction. -/
theorem all_twists {q n H : ℕ} (hn : 2 ≤ n)
    {x y : Fin (q+2) → ℕ} (hx : Separated (H + 2*n + 2) x)
    (hy : ∀ i, y i ≤ x i + n) (z : ℤ) :
    q + 2 - n < lengths x y z ∧ H < boxes x y z := by
  constructor
  · unfold lengths
    rw [card_filter, card_filter, Fin.sum_univ_castSucc, Fin.sum_univ_succ
      (fun i => if (y i : ℤ) < z then (1 : ℕ) else 0)]
    have hc : q+1 ≤ (∑ i : Fin (q+1), if z < (x i.castSucc : ℤ) then 1 else 0)
        + ∑ i : Fin (q+1), if (y i.succ : ℤ) < z then 1 else 0 := by
      rw [← sum_add_distrib]
      have hconst : q+1 = ∑ _ : Fin (q+1), (1 : ℕ) := by simp
      refine hconst.le.trans ?_
      apply sum_le_sum
      intro i _
      have := hx i
      have := hy i.succ
      split_ifs <;> omega
    omega
  · let i : Fin (q+1) := 0
    have h₁ := single_le_sum (f := fun j => ((x j : ℤ) - z).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i.castSucc)
    have h₂ := single_le_sum (f := fun j => (z - (y j : ℤ)).toNat)
      (fun _ _ => Nat.zero_le _) (mem_univ i.succ)
    have := hx i
    have := hy i.succ
    unfold boxes
    omega

theorem Shape.part_le {D N : ℕ} {x : Fin N → ℕ} (hx : Shape D x) (i : Fin N) :
    x i ≤ D := (single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hx.2

/-- At a specified defective gap, record that gap and the remaining q parts.
Their sum determines the sum of the two forgotten entries. -/
theorem one_gap_card {q D L : ℕ} (s : Finset (Fin (q+2) → ℕ))
    (hs : ∀ x ∈ s, Shape D x) (i : Fin (q+1))
    (hg : ∀ x ∈ s, x i.castSucc ≤ x i.succ + L) :
    s.card ≤ (L+1) * (D+1)^q := by
  let a := i.castSucc
  let b := i.succ
  have hab : b ≠ a := by simp [a, b, Fin.ext_iff]
  let t := ((univ : Finset (Fin (q+2))).erase a).erase b
  have ht : b ∈ (univ : Finset (Fin (q+2))).erase a := by simp [hab]
  have hcard : t.card = q := by
    unfold t
    rw [card_erase_of_mem ht, card_erase_of_mem (mem_univ a)]
    simp
  let enc (x : ↥s) : Fin (L+1) × (↥t → Fin (D+1)) :=
    (⟨x.val a - x.val b, by
      have h : x.val a ≤ x.val b + L := hg _ x.property
      omega⟩, fun j => ⟨x.val j.val, Nat.lt_succ_of_le ((hs _ x.property).part_le _)⟩)
  have hsum (x : ↥s) : (∑ j ∈ t, x.val j) + x.val b + x.val a = D := by
    unfold t
    rw [sum_erase_add _ _ ht, sum_erase_add _ _ (mem_univ a), (hs _ x.property).2]
  have hge (x : ↥s) : x.val b ≤ x.val a := (hs _ x.property).1 (by simp [a, b, Fin.le_def])
  have hi : Function.Injective enc := by
    intro x y h
    have hgap : x.val a - x.val b = y.val a - y.val b := congrArg (fun e => e.1.val) h
    have hrest (j) (hj : j ∈ t) : x.val j = y.val j :=
      congrArg (fun e => (e.2 ⟨j,hj⟩).val) h
    have hsub : (∑ j ∈ t, x.val j) = ∑ j ∈ t, y.val j := sum_congr rfl hrest
    have hx := hge x
    have hy := hge y
    have hsx := hsum x
    have hsy := hsum y
    rw [hsub] at hsx
    apply Subtype.ext
    funext j
    by_cases hja : j = a
    · subst j; omega
    by_cases hjb : j = b
    · subst j; omega
    exact hrest j (by simp [t, hja, hjb])
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hcard]
    using Fintype.card_le_of_injective enc hi

/-- Deleted source partition count, with no hidden asymptotic constant. -/
theorem deleted_card {q D L : ℕ} (s : Finset (Fin (q+2) → ℕ))
    (hs : ∀ x ∈ s, Shape D x) (hd : ∀ x ∈ s, ¬ Separated L x) :
    s.card ≤ (q+1) * (L+1) * (D+1)^q := by
  let gap (i : Fin (q+1)) := s.filter (fun x => x i.castSucc ≤ x i.succ + L)
  have hsub : s ⊆ univ.biUnion gap := by
    intro x hx
    have h := hd _ hx
    unfold Separated at h
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hx, le_of_not_gt hi⟩⟩
  have hgap (i : Fin (q+1)) : (gap i).card ≤ (L+1) * (D+1)^q :=
    one_gap_card _ (fun _ hx => hs _ (mem_filter.mp hx).1) i (fun _ hx => (mem_filter.mp hx).2)
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
    using sum_le_sum (s := univ) (fun i _ => hgap i)

/-- Weyl product in the convention of N weakly decreasing parts.
Natural subtraction is exact at all the factors for a shape. -/
noncomputable def weyl {N : ℕ} (x : Fin N → ℕ) : ℝ :=
  ∏ j, ∏ i ∈ Iio j, (1 + (↑(x i - x j) : ℝ) / ↑(j.val - i.val))

theorem weyl_le {D N : ℕ} {x : Fin N → ℕ} (hx : Shape D x) :
    weyl x ≤ ((D : ℝ)+1)^(N.choose 2) := by
  have hpow : ∑ j : Fin N, j.val = N.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i)]
    clear hx x
    induction N with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, Nat.choose_succ_succ n 1, Nat.choose_one_right, add_comm]
  rw [← hpow, ← prod_pow_eq_pow_sum]
  apply prod_le_prod₀ (fun _ _ => prod_nonneg (fun _ _ => by positivity))
  intro j _
  have hconst : ((D : ℝ)+1)^j.val = ∏ _i ∈ Iio j, ((D : ℝ)+1) := by simp
  rw [hconst]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i hi
  have hij : i.val < j.val := (show i < j from mem_Iio.mp hi)
  have hge : 1 ≤ (↑(j.val - i.val) : ℝ) := by exact_mod_cast (show 1 ≤ j.val - i.val by omega)
  rw [add_comm]
  exact add_le_add_left ((div_le_self (by positivity) hge).trans
    (by exact_mod_cast (Nat.sub_le (x i) (x j)).trans (hx.part_le i))) _

theorem weyl_nonneg {N : ℕ} (x : Fin N → ℕ) : 0 ≤ weyl x :=
  prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => by positivity))

/-- The exact polynomial envelope e_D for the deleted Cauchy mass. -/
def envelope (N L D : ℕ) := (N-1) * (L+1) * (D+1)^(N^2-2)

theorem deleted_mass {q D L : ℕ} (s : Finset (Fin (q+2) → ℕ))
    (hs : ∀ x ∈ s, Shape D x) (hd : ∀ x ∈ s, ¬ Separated L x) :
    ∑ x ∈ s, (weyl x)^2 ≤ (envelope (q+2) L D : ℝ) := by
  have hsq (x) (hx : x ∈ s) : weyl x ^ 2 ≤ (((D : ℝ)+1)^((q+2).choose 2))^2 :=
    pow_le_pow_left₀ (weyl_nonneg _) (weyl_le (hs _ hx)) _
  refine (sum_le_sum hsq).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc := deleted_card s hs hd
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity))
  have hexp : q + (q+2).choose 2 * 2 = (q+2)^2 - 2 := by
    have he : (q+2).choose 2 * 2 = (q+2)*(q+1) := by
      have hh := Nat.choose_mul_factorial_mul_factorial (n := q+2) (k := 2) (by omega)
      rw [Nat.add_sub_cancel, Nat.factorial_succ (q+1), Nat.factorial_succ q] at hh
      apply Nat.mul_right_cancel q.factorial_pos
      simpa only [Nat.factorial_two, mul_assoc] using hh
    rw [he]
    have hh : (q+2)^2 = q + (q+2)*(q+1) + 2 := by ring
    omega
  unfold envelope
  rw [← pow_mul, ← hexp, pow_add, show q+2-1 = q+1 by omega]
  push_cast
  exact le_of_eq (by ring)

open Filter Topology

/-- Hilbert function of the polynomial ring in N² coordinate entries. -/
def hilbert (N D : ℕ) := (D + (N^2 - 1)).choose (N^2 - 1)

private theorem asc_normalized (k h : ℕ) :
    Tendsto (fun D : ℕ => (((D+h+1).ascFactorial k : ℕ) : ℝ) / ((D:ℝ)+1)^k)
      atTop (𝓝 1) := by
  induction k with
  | zero => simp [Nat.ascFactorial_zero]
  | succ k ih =>
    have h0 : Tendsto (fun D : ℕ => (1 : ℝ) / ((D:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun D : ℕ => (1 : ℝ) + ((h:ℝ)+k)*(1 / ((D:ℝ)+1))) atTop (𝓝 1) := by
      simpa only [mul_zero, add_zero] using (h0.const_mul ((h:ℝ)+k)).const_add 1
    have h2 := h1.mul ih
    rw [one_mul] at h2
    refine h2.congr' (Eventually.of_forall ?_)
    intro D
    simp only [Nat.ascFactorial_succ, pow_succ]
    push_cast
    have hp : (D:ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem hilbert_normalized (N h : ℕ) :
    Tendsto (fun D : ℕ => (hilbert N (D+h) : ℝ) / ((D:ℝ)+1)^(N^2-1))
      atTop (𝓝 ((↑(N^2-1).factorial : ℝ)⁻¹)) := by
  let k := N^2 - 1
  have ht := (asc_normalized k h).const_mul ((↑k.factorial : ℝ)⁻¹)
  rw [mul_one] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro D
  unfold hilbert
  rw [Nat.ascFactorial_eq_factorial_mul_choose]
  push_cast
  rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (Nat.factorial_ne_zero k)

theorem envelope_normalized {N : ℕ} (hN : 2 ≤ N) (L : ℕ) :
    Tendsto (fun D : ℕ => (envelope N L D : ℝ) / ((D:ℝ)+1)^(N^2-1))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun D : ℕ => (1 : ℝ) / ((D:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 := h0.const_mul (↑((N-1)*(L+1)) : ℝ)
  rw [mul_zero] at h1
  refine h1.congr' (Eventually.of_forall ?_)
  intro D
  have hpow : N^2-1 = N^2-2+1 := by
    have : 4 ≤ N^2 := by nlinarith
    omega
  unfold envelope
  simp only [hpow, pow_succ _ (N^2-2), Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp

theorem deleted_fraction {N : ℕ} (hN : 2 ≤ N) (L : ℕ) :
    Tendsto (fun D : ℕ => (envelope N L D : ℝ) / hilbert N D) atTop (𝓝 0) := by
  have ht := (envelope_normalized hN L).div (hilbert_normalized N 0)
    (inv_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _)))
  rw [zero_div] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro D
  simp only [Pi.div_apply, add_zero]
  exact div_div_div_cancel_right₀ (by positivity) _ _

/-- The exact lower estimate after deleting the Cauchy components, with
d and R the original two ranks and c the source multiplicity dim E₁. -/
noncomputable def estimate (N n L D : ℕ) (d R c : ℝ) :=
  (d * hilbert N D - c * envelope N L D) / (R * hilbert N (D+n))

theorem estimate_limit {N : ℕ} (hN : 2 ≤ N) (n L : ℕ) (d R c : ℝ) (hR : 0 < R) :
    Tendsto (fun D : ℕ => estimate N n L D d R c) atTop (𝓝 (d/R)) := by
  have hfac : (↑(N^2-1).factorial : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _))
  have ht := (((hilbert_normalized N 0).const_mul d).sub
    ((envelope_normalized hN L).const_mul c)).div ((hilbert_normalized N n).const_mul R)
      (mul_ne_zero hR.ne' hfac)
  rw [mul_zero, sub_zero, mul_div_mul_right _ _ hfac] at ht
  refine ht.congr' (Eventually.of_forall ?_)
  intro D
  simp only [Pi.div_apply, add_zero, ← mul_div_assoc, ← sub_div, estimate]
  exact div_div_div_cancel_right₀ (by positivity) _ _

section Linear
open Module

variable {K E F G : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  [AddCommGroup F] [Module K F] [AddCommGroup G] [Module K G]

/-- Restricting a source to the kernel of a linear test costs at most
the rank of the test, and cannot increase the rank of a split input. -/
theorem restrict_rank (f : E →ₗ[K] F) (test : E →ₗ[K] G) :
    finrank K (LinearMap.range (f.domRestrict (LinearMap.ker test))) ≤
      finrank K (LinearMap.range f) ∧
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (f.domRestrict (LinearMap.ker test))) +
      finrank K (LinearMap.range test) := by
  let S := LinearMap.ker test
  change finrank K (LinearMap.range (f.comp S.subtype)) ≤ finrank K (LinearMap.range f) ∧
    finrank K (LinearMap.range f) ≤ finrank K (LinearMap.range (f.comp S.subtype)) +
      finrank K (LinearMap.range test)
  refine ⟨Submodule.finrank_mono (LinearMap.range_comp_le_range _ _), ?_⟩
  have h := Submodule.finrank_mono (Submodule.map_comap_le S.subtype (LinearMap.ker f))
  rw [Submodule.finrank_map_subtype_eq, ← LinearMap.ker_comp] at h
  have h₁ := f.finrank_range_add_finrank_ker
  have h₂ := (f.comp S.subtype).finrank_range_add_finrank_ker
  have h₃ : finrank K (LinearMap.range test) + finrank K S = finrank K E :=
    test.finrank_range_add_finrank_ker
  omega

/-- All defective source shapes, with trailing zeros included. -/
noncomputable def deleted (q L D : ℕ) : Finset (Fin (q+2) → ℕ) := by
  classical
  exact (univ.image (fun x : Fin (q+2) → Fin (D+1) => fun i => (x i).val)).filter
    (fun x => Shape D x ∧ ¬ Separated L x)

theorem mem_deleted {q D L : ℕ} {x : Fin (q+2) → ℕ} :
    x ∈ deleted q L D ↔ Shape D x ∧ ¬ Separated L x := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_image.mpr ?_, h⟩
    exact ⟨fun i => ⟨x i, Nat.lt_succ_of_le (h.1.part_le i)⟩, mem_univ _, rfl⟩

/-- A source test takes the components indexed by deleted shapes.
We need only the Cauchy dimension inequality, not surjectivity of the projection. -/
theorem cauchy_rank_loss {q D L c : ℕ} {V : ↥(deleted q L D) → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)] [∀ x, FiniteDimensional K (V x)]
    (hdim : ∀ x, (finrank K (V x) : ℝ) ≤ c * (weyl x.val)^2)
    (test : E →ₗ[K] ((x : ↥(deleted q L D)) → V x)) (f : E →ₗ[K] F) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (f.domRestrict (LinearMap.ker test))) +
        c * envelope (q+2) L D := by
  refine (restrict_rank f test).2.trans (Nat.add_le_add_left ?_ _)
  refine (Submodule.finrank_le (LinearMap.range test)).trans ?_
  rw [Module.finrank_pi_fintype]
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_sum, Nat.cast_mul]
  refine (sum_le_sum (fun x _ => hdim x)).trans ?_
  rw [← mul_sum, sum_coe_sort _ (fun x => (weyl x)^2)]
  exact mul_le_mul_of_nonneg_left (deleted_mass _
    (fun _ h => (mem_deleted.mp h).1) (fun _ h => (mem_deleted.mp h).2)) (Nat.cast_nonneg c)

variable {B ι : Type*} [AddCommGroup B] [Module K B]

/-- The maximum rank on the given family of split inputs. -/
noncomputable def splitMax (M : B →ₗ[K] E →ₗ[K] F) (split : ι → B) :=
  ⨆ i, finrank K (LinearMap.range (M (split i)))

theorem splitMax_pos (M : B →ₗ[K] E →ₗ[K] F) (split : ι → B) (P : B)
    (hP : P ∈ Submodule.span K (Set.range split)) (h : 0 < finrank K (LinearMap.range (M P))) :
    0 < splitMax M split := by
  have hb : BddAbove (Set.range (fun i => finrank K (LinearMap.range (M (split i))))) := by
    refine ⟨finrank K E, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (M (split i)).finrank_range_le
  by_contra! hz
  have hu : Submodule.span K (Set.range split) ≤ LinearMap.ker M := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.range_eq_bot.mp
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero ((le_ciSup hb i).trans hz))
  have he := LinearMap.mem_ker.mp (hu hP)
  rw [he, LinearMap.range_zero, finrank_bot] at h
  omega

noncomputable def prune (M : B →ₗ[K] E →ₗ[K] F) (test : E →ₗ[K] G) :
    B →ₗ[K] (LinearMap.ker test) →ₗ[K] F :=
  ((LinearMap.ker test).subtype.lcomp K F).comp M

omit [FiniteDimensional K E] in
theorem prune_apply (M : B →ₗ[K] E →ₗ[K] F) (test : E →ₗ[K] G) (b : B) :
    prune M test b = (M b).domRestrict (LinearMap.ker test) := rfl

noncomputable def quotient (M : B →ₗ[K] E →ₗ[K] F) (split : ι → B) (P : B) : ℝ :=
  (finrank K (LinearMap.range (M P)) : ℝ) / splitMax M split

theorem hilbert_pos (N D : ℕ) : 0 < hilbert N D :=
  Nat.choose_pos (Nat.le_add_left _ _)

/-- Finite-D transfer beyond a nonnegative threshold. The unpruned amplification
bounds and component dimensions are explicit inputs. All restrictions, actual
split maxima, and quotient inequalities following those inputs are proved here. -/
theorem prune_threshold {q D L n c d R : ℕ} {θ : ℝ} {V : ↥(deleted q L D) → Type*}
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)] [∀ x, FiniteDimensional K (V x)]
    (hdim : ∀ x, (finrank K (V x) : ℝ) ≤ c * (weyl x.val)^2)
    (test : E →ₗ[K] ((x : ↥(deleted q L D)) → V x))
    (M : B →ₗ[K] E →ₗ[K] F) (split : ι → B) (P : B)
    (hP : P ∈ Submodule.span K (Set.range split))
    (hd : d * hilbert (q+2) D ≤ finrank K (LinearMap.range (M P)))
    (hs : ∀ i, finrank K (LinearMap.range (M (split i))) ≤ R * hilbert (q+2) (D+n))
    (hR : 0 < R) (hθ : 0 ≤ θ) (he : θ < estimate (q+2) n L D d R c) :
    0 < splitMax (prune M test) split ∧ θ < quotient (prune M test) split P := by
  have hr : splitMax (prune M test) split ≤ R * hilbert (q+2) (D+n) :=
    ciSup_le' (fun i => (restrict_rank (M (split i)) test).1.trans (hs i))
  have htarget : d * hilbert (q+2) D ≤ finrank K (LinearMap.range (prune M test P)) +
      c * envelope (q+2) L D := hd.trans (cauchy_rank_loss hdim test (M P))
  have hc : (d:ℝ) * hilbert (q+2) D - c * envelope (q+2) L D ≤
      finrank K (LinearMap.range (prune M test P)) := sub_le_iff_le_add.mpr (by exact_mod_cast htarget)
  have hpos : 0 < (R:ℝ) * hilbert (q+2) (D+n) := by
    exact_mod_cast (Nat.mul_pos hR (hilbert_pos (q+2) (D+n)))
  have hlt := ((lt_div_iff₀ hpos).mp he).trans_le hc
  have hp : 0 < finrank K (LinearMap.range (prune M test P)) :=
    Nat.cast_pos.mp ((mul_nonneg hθ hpos.le).trans_lt hlt)
  have hmax := splitMax_pos (prune M test) split P hP hp
  refine ⟨hmax, (lt_div_iff₀ (Nat.cast_pos.mpr hmax)).mpr ?_⟩
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hr) hθ).trans_lt hlt

end Linear

/-! An indexed Cauchy presentation with every source shape and every
target shape represented. The block spaces may have arbitrary multiplicities. -/

section Indexed

/-- All source partitions in degree D. -/
noncomputable def partitions (q D : ℕ) : Finset (Fin (q+2) → ℕ) := by
  classical
  exact (univ.image (fun x : Fin (q+2) → Fin (D+1) => fun i => (x i).val)).filter (Shape D)

theorem mem_partitions {q D : ℕ} {x : Fin (q+2) → ℕ} :
    x ∈ partitions q D ↔ Shape D x := by
  classical
  constructor
  · intro h
    exact (mem_filter.mp h).2
  · intro h
    refine mem_filter.mpr ⟨mem_image.mpr ?_, h⟩
    exact ⟨fun i => ⟨x i, Nat.lt_succ_of_le (h.part_le i)⟩, mem_univ _, rfl⟩

open Module
variable {q D L n : ℕ} {K B ι : Type*} [Field K] [AddCommGroup B] [Module K B]
  {V : ↥(partitions q D) → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
  {W : ↥(partitions q (D+n)) → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module K (W y)]

/-- Inclusion of the deleted indices into the full Cauchy index set. -/
def sourceIndex (x : ↥(deleted q L D)) : ↥(partitions q D) :=
  ⟨x.val, mem_partitions.mpr (mem_deleted.mp x.property).1⟩

/-- Project onto exactly the deleted coordinates. -/
noncomputable def deletion (K : Type*) [Field K] (L : ℕ) (V : ↥(partitions q D) → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)] :
    ((x : ↥(partitions q D)) → V x) →ₗ[K] ((x : ↥(deleted q L D)) → V (sourceIndex x)) :=
  LinearMap.pi (fun x => LinearMap.proj (sourceIndex x))

/-- The retained vectors have an explicit basis-free coordinate description. -/
theorem retained_iff (a : (x : ↥(partitions q D)) → V x) :
    a ∈ LinearMap.ker (deletion K L V) ↔ ∀ x, a x ≠ 0 → Separated L x.val := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h x hx
    by_contra hbad
    let y : ↥(deleted q L D) := ⟨x.val, mem_deleted.mpr ⟨mem_partitions.mp x.property, hbad⟩⟩
    exact hx (congrFun h y)
  · intro h
    funext x
    by_contra hx
    exact (mem_deleted.mp x.property).2 (h (sourceIndex x) hx)

/-- Every surviving source coordinate is realized by the full original
component, without a change of basis or any restriction on the target. -/
noncomputable def keptInclusion (K : Type*) [Field K] (V : ↥(partitions q D) → Type*)
    [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)] (x : ↥(partitions q D))
    (hx : Separated L x.val) : V x →ₗ[K] LinearMap.ker (deletion K L V) :=
  (LinearMap.single K V x).codRestrict _ (by
    intro v
    apply (retained_iff _).mpr
    intro y hy
    by_cases e : y = x
    · exact e.symm ▸ hx
    · exact (hy (Pi.single_eq_of_ne e v)).elim)

/-- For an actual nonzero coordinate block of the pruned family, both
deep inequalities hold for every common determinant twist. The only
representation-theoretic input is the upper Pieri increment on the
unpruned nonzero blocks. -/
theorem pruned_block {H : ℕ} (hn : 2 ≤ n)
    (M : B →ₗ[K] ((x : ↥(partitions q D)) → V x) →ₗ[K] ((y : ↥(partitions q (D+n))) → W y))
    (hPieri : ∀ b x y v, M b (Pi.single x v) y ≠ 0 → ∀ i, y.val i ≤ x.val i + n)
    (b : B) (x : ↥(partitions q D)) (y : ↥(partitions q (D+n))) (v : V x)
    (hx : Separated (H+2*n+2) x.val)
    (h : prune M (deletion K (H+2*n+2) V) b (keptInclusion K V x hx v) y ≠ 0) (z : ℤ) :
    q+2-n < lengths x.val y.val z ∧ H < boxes x.val y.val z :=
  all_twists hn hx (hPieri b x y v h) z

/-- For every sufficiently large D, *any* indexed amplification with
the manuscript's unpruned target and split bounds and Cauchy dimensions
retains the threshold. The test here is the actual projection onto all
source coordinates with a defective gap. -/
theorem indexed_threshold {H c d R : ℕ} (q n : ℕ) (hR : 0 < R) {θ : ℝ}
    (hθ : 0 ≤ θ) (hlt : θ < (d:ℝ)/R) :
    ∀ᶠ D : ℕ in atTop,
      ∀ (V : ↥(partitions q D) → Type) [∀ x, AddCommGroup (V x)] [∀ x, Module K (V x)]
        [∀ x, FiniteDimensional K (V x)] (F : Type) [AddCommGroup F] [Module K F]
        (M : B →ₗ[K] ((x : ↥(partitions q D)) → V x) →ₗ[K] F) (split : ι → B) (P : B),
      (∀ x, (finrank K (V x) : ℝ) ≤ c * (weyl x.val)^2) →
      P ∈ Submodule.span K (Set.range split) →
      d * hilbert (q+2) D ≤ finrank K (LinearMap.range (M P)) →
      (∀ i, finrank K (LinearMap.range (M (split i))) ≤ R * hilbert (q+2) (D+n)) →
      0 < splitMax (prune M (deletion K (H+2*n+2) V)) split ∧
      θ < quotient (prune M (deletion K (H+2*n+2) V)) split P := by
  have hv := (estimate_limit (N := q+2) (by omega) n (H+2*n+2) d R c
    (Nat.cast_pos.mpr hR)).eventually_const_lt hlt
  refine hv.mono ?_
  intro D hD V _ _ _ F _ _ M split P hdim hP hd hs
  exact prune_threshold (fun i => hdim (sourceIndex i)) (deletion K (H+2*n+2) V)
    M split P hP hd hs hR hθ hD

end Indexed
end
end PermPaper4Barriers.Deep

