module
public import PermR107Core.BudgetSorted

@[expose] public section
noncomputable section
namespace PermR107Core
open Finset

variable {n k : ℕ}

theorem ordered_monotone (x : Fin n → ℝ) :
    SortedPrefix (ordered (Tuple.sort x) x) n := by
  intro i j hij hj
  simp only [ordered, dite_eq_left hj, dite_eq_left (lt_of_le_of_lt hij hj)]
  exact Tuple.monotone_sort x (show (⟨i,by omega⟩ : Fin n) ≤ ⟨j,hj⟩ from hij)

/-- A weight comparison at every subset, used only at the strict breaks
of the minimizing marginal. -/
theorem marginal_variance_comparison {M : Matroid (Fin n)}
    (hk : k ≤ slotRank M univ) {x : Fin n → ℝ}
    (hx : x ∈ marginals M k) (hm : IsMinOn sqNorm (marginals M k) x)
    (d : ℕ → ℝ) (hd : (∑ i ∈ range n, d i) = k)
    (hp : ∀ A : Finset (Fin n), (∑ i ∈ range A.card, d i) ≤ (min k (slotRank M A) : ℕ))
    (c : ℝ) :
    (∑ i, (x i - c)^2) ≤ ∑ j ∈ range n, (d j - c)^2 := by
  let σ := Tuple.sort x
  have hs := ordered_monotone x
  rw [← ordered_sum σ x (fun y => (y-c)^2)]
  refine strict_break_variance hs ?_ ?_ c
  · rw [initSlots_sum _ _ le_rfl, initSlots_full, (marginal_sum_rank hx univ).1, hd]
  · intro i hi his
    rw [strict_prefix_saturated hk hx hm σ hs i hi his]
    simpa [initSlots_card σ hi.le] using hp (initSlots σ (i+1))

theorem strict_break_max {u : ℕ → ℝ} (hs : SortedPrefix u n) (b : ℝ)
    (hzero : (∑ i ∈ range n, u i) ≤ n * b)
    (hb : ∀ i, i+1 < n → u i < u (i+1) →
      (∑ j ∈ range n, u j) ≤ (∑ j ∈ range (i+1), u j) + ((n:ℝ)-(i+1)) * b) :
    ∀ i < n, u i ≤ b := by
  intro i hi
  by_contra! h
  have hex : ∃ a, a < n ∧ b < u a := ⟨i,hi,h⟩
  let a := Nat.find hex
  have ha : a < n ∧ b < u a := Nat.find_spec hex
  have htail : ((n:ℝ) - a)*b < ∑ j ∈ Ico a n, u j := by
    have hlt : (∑ _ ∈ Ico a n, b) < ∑ j ∈ Ico a n, u j :=
      sum_lt_sum_of_nonempty ⟨a,mem_Ico.mpr ⟨le_rfl,ha.1⟩⟩ (fun j hj =>
        ha.2.trans_le (hs a j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2))
    simpa [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub ha.1.le] using hlt
  have hsum := sum_range_add_sum_Ico u ha.1.le
  have hu : (∑ j ∈ range n, u j) ≤ (∑ j ∈ range a, u j) + ((n:ℝ)-a)*b := by
    by_cases hz : a = 0
    · simpa [hz] using hzero
    · have hprev : u (a-1) ≤ b := le_of_not_gt (fun h' =>
        Nat.find_min hex (show a-1<a by omega) ⟨by omega,h'⟩)
      have hlt : u (a-1) < u (a-1+1) := by
        rw [show a-1+1=a by omega]; exact hprev.trans_lt ha.2
      have H := hb (a-1) (by omega) hlt
      rw [show a-1+1=a by omega, Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one,
        sub_add_cancel] at H
      exact H
  linarith

def profStep (n k : ℕ) (D : ℕ → ℝ) (j : ℕ) : ℝ :=
  k / (n:ℝ) + D n / (2*n) - (D (j+1) - D j) / 2

theorem profStep_sum (D : ℕ → ℝ) (hz : D 0 = 0) (n k a : ℕ) :
    (∑ j ∈ range a, profStep n k D j) =
      a * (k / (n:ℝ) + D n / (2*n)) - D a / 2 := by
  unfold profStep
  rw [sum_sub_distrib, ← sum_div, sum_range_sub, hz, sub_zero, sum_const, card_range,
    nsmul_eq_mul]

theorem profStep_variance (D : ℕ → ℝ) (hz : D 0 = 0) (hn : 0 < n) (k : ℕ) :
    (∑ j ∈ range n, (profStep n k D j - k / (n:ℝ))^2) =
      (∑ j ∈ range n, (D (j+1)-D j)^2 / 4) - D n ^ 2 / (4*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have he (j : ℕ) : (profStep n k D j - k / (n:ℝ))^2 =
      (D (j+1)-D j)^2 / 4 - D n / (2*n) * (D (j+1)-D j) + (D n/(2*n))^2 := by
    unfold profStep
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_range_sub, hz, sub_zero,
    sum_const, card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Grouping the unit-step variance by the original constant-slope
segments gives exactly the paper's sum of (ΔD)^2/(4Δa). -/
theorem segment_variance {ι : Type*} [Fintype ι]
    (D : ℕ → ℝ) (J : ι → Finset ℕ) (δ : ι → ℝ)
    (hdis : Set.PairwiseDisjoint (↑(univ : Finset ι)) J)
    (hc : univ.biUnion J = range n)
    (hpos : ∀ i, 0 < (J i).card)
    (hlin : ∀ i j, j ∈ J i → D (j+1)-D j = δ i / (J i).card) :
    (∑ j ∈ range n, (D (j+1)-D j)^2 / 4) =
      ∑ i, (δ i)^2 / (4*(J i).card) := by
  rw [← hc, sum_biUnion hdis]
  refine sum_congr rfl fun i _ => ?_
  have hi : (0:ℝ) < (J i).card := by exact_mod_cast hpos i
  calc
    _ = ∑ _ ∈ J i, (δ i / (J i).card)^2 / 4 :=
      sum_congr rfl fun j hj => by rw [hlin i j hj]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; field_simp

/-- Lemma 3(b), eq. (8E). Only the endpoint chord of concavity and
monotonicity up to the endpoint are used. Every integer k below f(n)
is covered, in particular its floor. -/
theorem defect_profile_marginal (M : Matroid (Fin n)) (D : ℕ → ℝ)
    (hn : 0 < n) (hz : D 0 = 0)
    (hmono : ∀ a ≤ n, D a ≤ D n)
    (hchord : ∀ a ≤ n, (a:ℝ) * D n ≤ n * D a)
    (hrank : ∀ A : Finset (Fin n), ((A.card:ℝ)-D A.card)/2 ≤ slotRank M A)
    (hk : (k:ℝ) ≤ ((n:ℝ)-D n)/2) :
    ∃ x ∈ marginals M k, IsMinOn sqNorm (marginals M k) x ∧
      (∀ i, x i ≤ 1/2) ∧ (∑ i, (x i - k/(n:ℝ))^2) ≤
        (∑ j ∈ range n, (D (j+1)-D j)^2 / 4) - D n ^ 2 / (4*n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk' : k ≤ slotRank M univ := by
    have h := hrank univ
    rw [card_univ, Fintype.card_fin] at h
    exact_mod_cast hk.trans h
  obtain ⟨x,hx,hm⟩ := marginal_min_exists hk'
  refine ⟨x,hx,hm,?_,?_⟩
  · let σ := Tuple.sort x
    let u := ordered σ x
    have hs : SortedPrefix u n := ordered_monotone x
    have hsum : (∑ j ∈ range n, u j) = k := by
      unfold u
      rw [initSlots_sum _ _ le_rfl, initSlots_full, (marginal_sum_rank hx univ).1]
    have hmax : ∀ j < n, u j ≤ 1/2 := by
      apply strict_break_max hs
      · rw [hsum]
        linarith [hmono 0 (by omega)]
      intro j hj hlt
      have hb := strict_prefix_saturated hk' hx hm σ hs j hj hlt
      have hc := initSlots_card σ hj.le
      have hr := hrank (initSlots σ (j+1))
      rw [hc, Nat.cast_add, Nat.cast_one] at hr
      rw [hsum]
      unfold u
      rw [hb,Nat.cast_min, ← min_add_add_right]
      have hle : (j:ℝ)+1 ≤ n := by exact_mod_cast hj.le
      exact le_min (by linarith) (by linarith [hmono (j+1) hj.le])
    intro i
    have h := hmax (σ.symm i).val (σ.symm i).isLt
    simpa [u, ordered] using h
  · rw [← profStep_variance D hz hn k]
    refine marginal_variance_comparison hk' hx hm (profStep n k D) ?_ ?_ _
    · rw [profStep_sum D hz]
      field_simp
      ring
    intro A
    have ha : A.card ≤ n := by simpa using card_le_univ A
    have ha' : (A.card:ℝ) ≤ n := by exact_mod_cast ha
    rw [profStep_sum D hz, Nat.cast_min]
    refine le_min ?_ (le_trans ?_ (hrank A))
    · field_simp
      nlinarith [hchord A.card ha, mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) k)]
    · field_simp
      nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α := ℝ) A.card)]

/-- Lemma 3(c). The second branch gives a nonempty set and the exact
integer floor used by the low-rank endpoint test. -/
theorem uniform_marginal_dichotomy (M : Matroid (Fin n)) (hk : 1 ≤ k) (hkn : k ≤ n/2) :
    ((∀ A : Finset (Fin n), k * A.card ≤ n * slotRank M A) ∧
      (fun _ : Fin n => k / (n:ℝ)) ∈ marginals M k) ∨
    (∃ A : Finset (Fin n), A.Nonempty ∧ slotRank M A ≤ (k*A.card-1)/n) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  by_cases h : ∀ A : Finset (Fin n), k * A.card ≤ n * slotRank M A
  · left
    refine ⟨h,?_⟩
    have hr : k ≤ slotRank M univ := by
      have ht := h univ
      rw [card_univ,Fintype.card_fin,mul_comm k] at ht
      exact Nat.le_of_mul_le_mul_left ht hn
    obtain ⟨x,hx,hm⟩ := marginal_min_exists hr
    let c := (k:ℝ)/n
    have hd : (∑ _ ∈ range n, c) = k := by
      rw [sum_const,card_range,nsmul_eq_mul]
      unfold c
      field_simp
    have hp : ∀ A : Finset (Fin n), (∑ _ ∈ range A.card, c) ≤ (min k (slotRank M A) : ℕ) := by
      intro A
      have ha : A.card ≤ n := by simpa using card_le_univ A
      unfold c
      rw [sum_const,card_range,nsmul_eq_mul,← mul_div_assoc, Nat.cast_min]
      apply le_min
      · rw [div_le_iff₀ hn',mul_comm]
        exact_mod_cast Nat.mul_le_mul_left k ha
      · rw [div_le_iff₀ hn',mul_comm, mul_comm _ (n:ℝ)]
        exact_mod_cast h A
    have hv := marginal_variance_comparison hr hx hm (fun _ => c) hd hp c
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), sum_const_zero] at hv
    have hz := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => (x i-c)^2)
      (fun i _ => sq_nonneg _)).mp (le_antisymm hv (sum_nonneg fun i _ => sq_nonneg _))
    have he : x = fun _ => c := funext fun i => sub_eq_zero.mp
      (sq_eq_zero_iff.mp (hz i (mem_univ i)))
    rw [he] at hx
    exact hx
  · right
    push Not at h
    obtain ⟨A,hA⟩ := h
    refine ⟨A,card_pos.mp (by by_contra! h'; rw [show A.card = 0 by omega, mul_zero] at hA; omega),
      (Nat.le_div_iff_mul_le hn).mpr ?_⟩
    rw [mul_comm]
    omega

end PermR107Core
