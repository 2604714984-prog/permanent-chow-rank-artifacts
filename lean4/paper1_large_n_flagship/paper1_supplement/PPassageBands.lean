import PermExit1P3.Sizes
import PermExit1.MergeGrowth

/-! Scalar arms in the passage through the two quotients.
Both copies of a source are retained when the endpoints coincide. -/
noncomputable section
namespace Paper1.Passage
open PermExit1P3 Finset
universe u
set_option maxHeartbeats 1500000

def start : ℕ := max Perm86.P2.Ground.start.{u} (max 1000000000000 (⌈Real.exp 8000⌉₊ + 1))

variable {n : ℕ}

theorem large (hn : start.{u} ≤ n) : Perm86.P2.Ground.start.{u} ≤ n :=
  (le_max_left _ _).trans hn

theorem tall (hn : start.{u} ≤ n) : Tall n := by
  have h := (le_max_right _ _).trans hn
  have he : ⌈Real.exp 8000⌉₊ < n := (le_max_right _ _).trans h
  have he' : Real.exp 8000 < n :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast he)
  exact ⟨(le_max_left _ _).trans h,
    (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans he')).mpr he'⟩

def head (n : ℕ) (a : Bool) := headAt n (endW n a)
def len (n : ℕ) (a : Bool) := arrows n (endW n a)
def count (n : ℕ) := len n false + len n true
def atStep (n : ℕ) (a : Bool) (t : ℕ) := head n a + 2 * t

/-- The disjoint sum of the two labeled intervals, enumerated consecutively. -/
def index (n : ℕ) : (Fin (len n false) ⊕ Fin (len n true)) ≃ Fin (count n) :=
  finSumFinEquiv

def degree (n : ℕ) (i : Fin (count n)) : ℕ :=
  Sum.elim (fun t : Fin (len n false) => atStep n false t)
    (fun t : Fin (len n true) => atStep n true t) ((index n).symm i)

theorem degree_left (t : Fin (len n false)) :
    degree n (index n (.inl t)) = atStep n false t := by
  simp only [degree, Equiv.symm_apply_apply, Sum.elim_inl]

theorem degree_right (t : Fin (len n true)) :
    degree n (index n (.inr t)) = atStep n true t := by
  simp only [degree, Equiv.symm_apply_apply, Sum.elim_inr]

theorem degree_sum (f : ℕ → ℝ) :
    ∑ i : Fin (count n), f (degree n i) =
    (∑ t ∈ range (len n false), f (atStep n false t)) +
      ∑ t ∈ range (len n true), f (atStep n true t) := by
  rw [← Equiv.sum_comp (index n), Fintype.sum_sum_type,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp only [degree_left, degree_right]

theorem end_bounds (n : ℕ) (a : Bool) :
    n / 2 ≤ endW n a ∧ endW n a ≤ n / 2 + 1 ∧ endW n a ≤ n := by
  unfold endW
  split <;> omega

theorem arrive (n : ℕ) (a : Bool) : atStep n a (len n a) = endW n a := by
  have hp : head n a % 2 = endW n a % 2 :=
    (alignSpec (show n / 2 - radius n ≤ endW n a by have := end_bounds n a; omega)).2.2.2
  have hl : head n a ≤ endW n a :=
    (alignSpec (show n / 2 - radius n ≤ endW n a by have := end_bounds n a; omega)).2.2.1
  change head n a + 2 * ((endW n a - head n a) / 2) = endW n a
  omega

theorem along (n : ℕ) (a : Bool) (t : Fin (len n a)) :
    atStep n a t ∈ sources (endW n a) ∧ head n a ≤ atStep n a t := by
  have := arrive n a
  unfold atStep at *
  simp only [sources, mem_filter, mem_range]
  omega

theorem degree_mem (i : Fin (count n)) :
    ∃ a, degree n i ∈ sources (endW n a) ∧ head n a ≤ degree n i := by
  obtain ⟨t, rfl⟩ := (index n).surjective i
  cases t with
  | inl t => rw [degree_left]; exact ⟨false, along n false t⟩
  | inr t => rw [degree_right]; exact ⟨true, along n true t⟩

theorem degree_of_source (a : Bool) (j : ℕ) (hs : j ∈ sources (endW n a)) (hj : head n a ≤ j) :
    ∃ i, degree n i = j := by
  have hp := arrive n a
  unfold atStep at hp
  simp only [sources, mem_filter, mem_range] at hs
  let t : Fin (len n a) := ⟨(j - head n a) / 2, by omega⟩
  have eq : atStep n a t = j := by simp only [atStep, t]; omega
  cases a
  · exact ⟨_, (degree_left t).trans eq⟩
  · exact ⟨_, (degree_right t).trans eq⟩

variable (W : WWindowBounds n)

include W in
theorem head_bounds (a : Bool) : 2 ≤ head n a ∧ head n a + 4 ≤ endW n a := by
  have hs := (W.heads a).1
  have ht := W.last a
  unfold head
  omega

def bands : Bands n where
  left := endW n false
  right := endW n true
  ends := by simp [endW]; omega
  room := ⟨(head_bounds W false).2, (head_bounds W true).2⟩

include W in
theorem right_len : 2 ≤ len n true := by
  have h := (head_bounds W true).2
  have ht := arrive n true
  unfold atStep at ht
  omega

def last : Fin (count n) := index n (.inr ⟨len n true - 1, by have := right_len W; omega⟩)
def prev : Fin (count n) := index n (.inr ⟨len n true - 2, by have := right_len W; omega⟩)

theorem last_degree : degree n (last W) = primary n := by
  have hr := right_len W
  have he := arrive n true
  unfold last
  rw [degree_right]
  unfold primary atStep at *
  dsimp only
  omega

theorem prev_degree : degree n (prev W) + 2 = primary n := by
  have hr := right_len W
  have he := arrive n true
  unfold prev
  rw [degree_right]
  unfold primary atStep at *
  dsimp only
  omega

include W in
theorem bounds (i : Fin (count n)) :
    2 ≤ degree n i ∧ degree n i + 2 ≤ n ∧ 2 * degree n i ≤ n ∧
    |(degree n i : ℝ) - n / 2| ≤ 4 * Perm86.P2.power n 3 4 + 2 ∧
    |((n - degree n i - 2 : ℕ) : ℝ) - n / 2| ≤ 4 * Perm86.P2.power n 3 4 + 4 := by
  obtain ⟨a, ha, hb⟩ := degree_mem i
  have hs := W.source a _ ha hb
  have h := (head_bounds W a).1
  have hend := end_bounds n a
  simp only [sources, mem_filter, mem_range] at ha
  exact ⟨by omega, by omega, by omega, hs⟩

/-- Telescope the two radicals separately on each labeled interval. -/
theorem telescope (n : ℕ) (l o g : ℕ → ℝ) :
    ((l (head n false) + o (head n false)) / 2 + (l (head n true) + o (head n true)) / 2) +
      ∑ i : Fin (count n),
        ((g (degree n i) + l (degree n i + 2) - l (degree n i)) +
         (g (degree n i) + o (degree n i + 2) - o (degree n i))) / 2 =
    ((l (endW n false) + o (endW n false)) / 2 + (l (endW n true) + o (endW n true)) / 2) +
      ∑ i : Fin (count n), g (degree n i) := by
  let D (j : ℕ) := ((g j + l (j + 2) - l j) + (g j + o (j + 2) - o j)) / 2
  have walk (a : Bool) :
      (l (head n a) + o (head n a)) / 2 + ∑ t ∈ range (len n a), D (atStep n a t) =
      (l (endW n a) + o (endW n a)) / 2 + ∑ t ∈ range (len n a), g (atStep n a t) := by
    have h := rootTelescope (len n a) (fun t => g (atStep n a t))
      (fun t => l (atStep n a t)) (fun t => o (atStep n a t))
    have step (t : ℕ) : atStep n a (t + 1) = atStep n a t + 2 := by unfold atStep; omega
    have zero : atStep n a 0 = head n a := by simp [atStep]
    simp only [zero, step, arrive] at h
    exact h
  rw [degree_sum (n := n) D, degree_sum (n := n) g]
  linarith [walk false, walk true]

end Paper1.Passage
