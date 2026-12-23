import PSumPassage

/-! Recovering the fee charged to the last two arrows from actual
scalar readings, and paying the sum with the scalar passage estimate. -/
noncomputable section
namespace Paper1.Passage
open PermExit1 Finset PermExit1P3 Perm86.Merge.W
open PermExit1P3.Book
open scoped Classical Real
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v} [Fintype ι]
    (L : ι → Parent K n) (n2 : 2 ≤ n) (c : WBoardScale n) (o : Split44 (reads L n2) univ)
    (t : Transport o (ledger L n2 univ))

theorem fee_normalize (x y : ℝ) (hy : 0 < y) :
    min x (y - x) / y = mu (x / y) := by
  rw [div_eq_mul_inv, mul_comm, mul_min_of_nonneg _ _ (inv_nonneg.mpr hy.le),
    inv_mul_eq_div, inv_mul_eq_div, sub_div, div_self hy.ne']
  rfl

/- The low group is exactly the weak inequality, including the midpoint. -/
include c in
theorem fee_eq (xs : List ι) (i : ι) (ys : List ι) (he : o.H ++ o.B = xs ++ i :: ys) :
    t.fee i = A L n2 ((reads L n2).before univ ∪ xs.toFinset) i := by
  let S := (reads L n2).before univ ∪ xs.toFinset
  have hi : i ∈ (reads L n2).hard univ := by rw [← o.cover, he]; simp
  have hh := (end_bounds n true).2.2
  have hp : primary n ≤ n := (Nat.sub_le _ _).trans hh
  have hpos := layerPos hp
  obtain ⟨hv, hb, hk⟩ := t.readsAt xs i ys he
  have vn : t.v i / layer n (primary n) = v L n2 S i (primary n) := by
    rw [hv, v, dite_eq_left hp]
    rfl
  have bn : t.bp i / layer n (primary n) = b L n2 S i (primary n) := by
    rw [hb, sub_div]
    exact (insert_bill L n2 S i _ hp).1
  have kn : t.bh i / d n = b L n2 S i (endW n true) := by
    rw [hk, d, c.window.ends, sub_div]
    exact (insert_bill L n2 S i _ hh).1
  have low : i ∈ o.B ↔ v L n2 S i (primary n) ≤ 1 / 2 := by
    rw [(t.classify i hi).2, ← vn, div_le_iff₀ hpos]
    constructor <;> intro h <;> linarith
  change t.fee i = A L n2 S i
  rw [Transport.fee, add_div, fee_normalize _ _ hpos, fee_normalize _ _ hpos, vn, bn, A]
  by_cases h : i ∈ o.B
  · rw [ite_eq_left h, ite_eq_left (low.mp h), kn]
  · rw [ite_eq_right h, ite_eq_right (mt low.mpr h), zero_div]

omit [Fintype ι] [CharZero K] in
theorem A_le_Gamma (W : WWindowBounds n) (S : Finset ι) (i : ι) :
    A L n2 S i ≤ Gamma W L n2 S i := by
  have nonneg : 0 ≤ M W L n2 S i := by
    obtain ⟨k,hk⟩ := M_attained W L n2 S i
    have hj : degree n k ≤ n := by have := bounds W k; omega
    rw [hk]
    apply le_min
    · rw [v, dite_eq_left hj]; positivity
    · apply sub_nonneg.mpr
      linarith [(v_unit L n2 S i .inSide _ hj).2, (rho_unit (L i) .inSide (degree n k)).1]
  exact le_add_of_nonneg_left (add_nonneg (B_unit _).1 nonneg)

variable (gain : ∀ (xs : List ι) i ys, o.H ++ o.B = xs ++ i :: ys →
    t.gain i = potential L n2 ((reads L n2).before univ ∪ xs.toFinset) i)
    (nz : ∀ i j, L i j ≠ 0) (hn : Perm86.P2.Ground.start.{u} ≤ n)

include c gain nz hn in
theorem fee_le (i : ι) (hi : i ∈ (reads L n2).hard univ) :
    t.fee i ≤ 100 * (n : ℝ)^2 * t.gain i := by
  rw [← o.cover] at hi
  obtain ⟨xs,ys,he⟩ := List.append_of_mem (List.mem_toFinset.mp hi)
  rw [fee_eq L n2 c o t xs i ys he, gain xs i ys he]
  have h := passage_at c.window L n2 ((reads L n2).before univ ∪ xs.toFinset) i (nz i) hn
  exact (A_le_Gamma L n2 c.window _ i).trans (h.2.1.trans h.2.2)

include c gain nz hn in
theorem paid :
    t.Astar / (100 * (n : ℝ)^2) ≤ t.E ∧ Real.exp (-8 * √n) * t.Astar ≤ t.E := by
  have h : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have m := sum_le_sum (fee_le L n2 c o t gain nz hn)
  have eq : ∑ i ∈ (reads L n2).hard univ, t.fee i = t.Astar := by
    simp only [Transport.fee, sum_add_distrib, div_eq_mul_inv, ← sum_mul, Transport.Astar,
      Transport.theta, Transport.psi, Transport.low]
  rw [eq, ← mul_sum] at m
  have poly : t.Astar / (100 * (n : ℝ)^2) ≤ t.E :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact m)
  refine ⟨poly,?_⟩
  rw [show -8 * √n = -(8 * √n) by ring, Real.exp_neg, inv_mul_eq_div]
  exact (div_le_div_of_nonneg_left t.nonneg.2.2.2 (by positivity) c.absorb).trans poly

end Paper1.Passage
