import PPassageBands
import PermExit1.F4Core

/-! Physical quantities for the scalar two-arm bound. All readings at a
position use the same predecessor set E. The functions v, b, rho, H
include their binomial normalization. -/
noncomputable section
namespace Paper1.Passage
open PermExit1 PermExit1P3 Module Finset
open PermExit1.RootSide
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
    (W : WWindowBounds n) (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι) (i : ι)

def v (j : ℕ) : ℝ :=
  if hj : j ≤ n then (F4_0.vInc L n2 E i j hj : ℝ) / n.choose j else 0

def b (j : ℕ) : ℝ :=
  if hj : j ≤ n then (F4_0.bInc L n2 E i j hj : ℝ) / n.choose j else 0

def rho (P : Parent K n) (s : RootSide) (j : ℕ) : ℝ :=
  if hj : j ≤ n then (finrank K (root P j hj s) : ℝ) / n.choose j else 0

def H (P : Parent K n) : ℝ := (Htrue P (n / 2) (Nat.div_le_self n 2) : ℝ) / n.choose (n / 2)

def avg (P : Parent K n) (j : ℕ) := (rho P inSide j + rho P outSide j) / 2

def B (P : Parent K n) := avg P (head n false) + avg P (head n true)

def g (j : ℕ) := b L n2 E i (j + 2) - v L n2 E i j

def delta (s : RootSide) (j : ℕ) :=
  g L n2 E i j + rho (L i) s (j + 2) - rho (L i) s j

def M := Finset.univ.sup' ⟨last W, mem_univ _⟩
  (fun t : Fin (count n) => mu (v L n2 E i (degree n t)))

def A := mu (v L n2 E i (primary n)) + mu (b L n2 E i (primary n)) +
  if v L n2 E i (primary n) ≤ 1 / 2 then b L n2 E i (endW n true) else 0

def Gamma := B (L i) + M W L n2 E i + A L n2 E i

def potential := 1 - H (L i) + ∑ t : Fin (count n), g L n2 E i (degree n t)

theorem complementary (P : Parent K n) (j : ℕ) (hj : j ≤ n) :
    rho P inSide j + rho P outSide (n - j) = 1 - (Htrue P j hj : ℝ) / n.choose j := by
  have h := outer_rank P (n - j) (Nat.sub_le n j)
  have hs : finrank K (Phi P j hj) + finrank K (outer P (n - j) (Nat.sub_le n j)) =
      n.choose j := by
    have e : finrank K (Phi P (n - (n - j)) (Nat.sub_le _ _)) = finrank K (Phi P j hj) := by
      have eq (d k : ℕ) (hd : d ≤ n) (hk : k ≤ n) (e : d = k) :
          finrank K (Phi P d hd) = finrank K (Phi P k hk) := by subst k; rfl
      exact eq _ _ _ _ (Nat.sub_sub_self hj)
    rwa [e, Nat.choose_symm hj] at h
  have he : finrank K (inner P j hj) + finrank K (outer P (n-j) (Nat.sub_le n j)) +
      Htrue P j hj = n.choose j := by have := Htrue_add_inner P j hj; omega
  have hp : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
  simp only [rho, dite_eq_left hj, dite_eq_left (Nat.sub_le n j), root, Nat.choose_symm hj]
  rw [eq_sub_iff_add_eq, ← add_div, ← add_div, div_eq_iff hp.ne', one_mul]
  exact_mod_cast he

theorem centers (P : Parent K n) : avg P (endW n false) + avg P (endW n true) = 1 - H P := by
  have hl := complementary P (n / 2) (Nat.div_le_self n 2)
  have hr := complementary P (n - n / 2) (Nat.sub_le n _)
  rw [Htrue_complement P _ (Nat.div_le_self n 2), Nat.sub_sub_self (Nat.div_le_self n 2),
    Nat.choose_symm (Nat.div_le_self n 2)] at hr
  change avg P (n / 2) + avg P (n - n / 2) = _
  unfold avg H
  linarith

theorem accounting :
    potential L n2 E i = B (L i) + ∑ t : Fin (count n),
      (delta L n2 E i inSide (degree n t) + delta L n2 E i outSide (degree n t)) / 2 := by
  unfold potential
  rw [← centers]
  exact (telescope n (rho (L i) inSide) (rho (L i) outSide) (g L n2 E i)).symm

theorem rho_unit (P : Parent K n) (s : RootSide) (j : ℕ) :
    0 ≤ rho P s j ∧ rho P s j ≤ 1 := by
  unfold rho
  split
  · rename_i hj
    have h := (root P j hj s).finrank_le
    rw [layer_finrank] at h
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem B_unit (P : Parent K n) : 0 ≤ B P ∧ B P ≤ 2 := by
  have h (j : ℕ) : 0 ≤ avg P j ∧ avg P j ≤ 1 := by
    unfold avg
    constructor <;> linarith [rho_unit P inSide j, rho_unit P outSide j]
  unfold B
  constructor <;> linarith [h (head n false), h (head n true)]

theorem v_lift (s : RootSide) (j : ℕ) (hj : j ≤ n) :
    Perm86.P2.density (lift (L i) j hj s (Vij (ordinary L n2) E i j hj)) =
    v L n2 E i j + rho (L i) s j := by
  unfold Perm86.P2.density Perm86.P2.dim v rho F4_0.vInc
  rw [dite_eq_left hj, dite_eq_left hj, preimageLift, Nat.cast_add, add_div]

theorem b_lift (s : RootSide) (j : ℕ) (hj : j ≤ n) :
    Perm86.P2.density (lift (L i) j hj s (Nij (ordinary L n2) E i j hj)) =
    b L n2 E i j + rho (L i) s j := by
  unfold Perm86.P2.density Perm86.P2.dim b rho F4_0.bInc
  rw [dite_eq_left hj, dite_eq_left hj, preimageLift, Nat.cast_add, add_div]

theorem v_unit (s : RootSide) (j : ℕ) (hj : j ≤ n) :
    0 ≤ v L n2 E i j + rho (L i) s j ∧ v L n2 E i j + rho (L i) s j ≤ 1 := by
  rw [← v_lift L n2 E i s j hj]
  exact Perm86.Merge.densityCap _

theorem b_unit (j : ℕ) (hj : j ≤ n) : 0 ≤ b L n2 E i j ∧ b L n2 E i j ≤ 1 := by
  have h := Perm86.Merge.densityCap (lift (L i) j hj inSide (Nij (ordinary L n2) E i j hj))
  rw [b_lift] at h
  constructor
  · rw [b, dite_eq_left hj]; positivity
  · linarith [rho_unit (L i) inSide j]

theorem mu_half (x : ℝ) : mu x ≤ 1 / 2 := by
  unfold mu
  linarith [min_le_left x (1 - x), min_le_right x (1 - x)]

theorem M_attained : ∃ t : Fin (count n), M W L n2 E i = mu (v L n2 E i (degree n t)) := by
  obtain ⟨t, _, h⟩ := Finset.exists_mem_eq_sup' (s := univ) ⟨last W, mem_univ _⟩
    (fun t => mu (v L n2 E i (degree n t)))
  exact ⟨t, h⟩

theorem A_le : A L n2 E i ≤ 2 := by
  have h := (b_unit L n2 E i _ (end_bounds n true).2.2).2
  unfold A
  split <;> linarith [mu_half (v L n2 E i (primary n)), mu_half (b L n2 E i (primary n))]

variable [CharZero K]

theorem low (P : Parent K n) (nz : ∀ t, P t ≠ 0) (j : ℕ) (hj : 2 * j ≤ n)
    (k : ℕ) (hk : k ≤ Htrue P j (by omega)) :
    let x := (k : ℝ) / n.choose j
    mu x ≤ 2 * mu (x + rho P inSide j) ∧ (x ≤ 1 / 2 → x + rho P inSide j ≤ 3 / 4) := by
  have hj' : j ≤ n := by omega
  have h := Perm86.Merge.lowPrice P hj' hj nz k hk
  dsimp only
  rw [rho, dite_eq_left hj']
  change mu _ ≤ 2 * mu (_ + (finrank K (inner P j hj') : ℝ) / n.choose j) ∧ _
  constructor
  · rw [← add_div, ← Nat.cast_add]
    exact h.2
  · intro hx
    have hp : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj'
    have he : (k : ℝ) + 2 * finrank K (inner P j hj') ≤ n.choose j := by exact_mod_cast h.1
    change _ + (finrank K (inner P j hj') : ℝ) / n.choose j ≤ _
    rw [← add_div, div_le_iff₀ hp]
    rw [div_le_iff₀ hp] at hx
    linarith

/-- The scalar Position record is constructed from the actual readings.
There are no external lift or transition hypotheses. -/
def position (nz : ∀ t, L i t ≠ 0) : Position (bands W) where
  B := B (L i)
  M := M W L n2 E i
  A := A L n2 E i
  P := potential L n2 E i
  di t := delta L n2 E i inSide (degree n t)
  dout t := delta L n2 E i outSide (degree n t)
  y t := v L n2 E i (degree n t) + rho (L i) inSide (degree n t)
  v t := v L n2 E i (degree n t)
  last := last W
  prev := prev W
  bp := b L n2 E i (primary n)
  bh := b L n2 E i (endW n true)
  shifted := b L n2 E i (primary n) + rho (L i) inSide (primary n)
  bounds := by
    obtain ⟨t, ht⟩ := M_attained W L n2 E i
    exact ⟨(B_unit _).1, (B_unit _).2, ht.trans_le (mu_half _), A_le L n2 E i⟩
  tel := accounting L n2 E i
  unit t := v_unit L n2 E i inSide _ (by have := bounds W t; omega)
  removeRoot := by
    intro t
    have lo := (bounds W t).2.2.1
    rw [v, dite_eq_left (show degree n t ≤ n by omega)]
    exact (low _ nz _ lo _ (Submodule.finrank_le _)).1
  attained := M_attained W L n2 E i
  preceding := by
    constructor
    · unfold delta g
      rw [prev_degree]
      ring
    · have lo := (bounds W (last W)).2.2.1
      rw [last_degree] at lo
      rw [b, dite_eq_left (show primary n ≤ n by omega)]
      exact (low _ nz _ lo _ (Submodule.finrank_le _)).1
  terminal := by
    rw [last_degree]
    constructor
    · unfold delta g
      rw [show primary n + 2 = endW n true from (W.last true).1]
      linarith [(rho_unit (L i) inSide (endW n true)).1]
    · have lo := (bounds W (last W)).2.2.1
      rw [last_degree] at lo
      rw [v, dite_eq_left (show primary n ≤ n by omega)]
      exact (low _ nz _ lo _ (Submodule.finrank_le _)).2
  transition := by rw [last_degree]; rfl

end Paper1.Passage
