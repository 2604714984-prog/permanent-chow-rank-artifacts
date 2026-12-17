module

public import PermExit1P2.RootLog

@[expose] public section
noncomputable section
namespace Perm86.P2.Starting
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n m d s b : ℕ} {L : Parent K n}
    {U R H P : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open _root_.Perm86.P2.Lex

open Initial
variable {z : EndPlan src} {a : OpeningScale n z}

theorem fixedPins (L : Parent K n) (R : Flags n) (l : ℕ)
    (h : R.card ≤ ⌊sam*n/2⌋₊) (eq : R.card+l=⌊sam*n⌋₊) :
    totalMean L R l ≤ (2/sam)^R.card*totalMean L ∅ ⌊sam*n⌋₊ := by
  have ps : 0 < sam := by linarith [samHalfRange.1]
  have g : ⌊sam*n⌋₊ ≤ n := by
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left (by positivity) (by linarith [samQuarter])
  induction R using Finset.induction_on generalizing l with
  | empty => simp at eq; simp [eq]
  | @insert i R hi ih =>
    rw [card_insert_of_notMem hi] at h eq ⊢
    have v := ih (l+1) (by omega) (by omega)
    have q : l < Rᶜ.card := by rw [card_compl,Fintype.card_fin];omega
    have p := pinBound Rᶜ (fun T => nullity L (R ∪ T)) l q
      (fun _ => nullityNonneg _ _) i (mem_compl.mpr hi)
    have u : (l+1:ℝ)*totalMean L (insert i R) l ≤ Rᶜ.card*totalMean L R (l+1) := by
      have e : (insert i R)ᶜ = Rᶜ.erase i := by ext;simp
      simpa only [totalMean,e,insert_union,union_insert] using p
    have m : (R.card:ℝ)+1 ≤ sam*n/2 := by
      exact_mod_cast (Nat.le_floor_iff (by positivity : 0 ≤ sam*n/2)).mp h
    have y : (R.card:ℝ)+1+l = ⌊sam*n⌋₊ := by exact_mod_cast eq
    have k : (Rᶜ.card:ℝ) ≤ n := by exact_mod_cast (show Rᶜ.card ≤ n by simpa using card_le_univ Rᶜ)
    have t : (Rᶜ.card:ℝ) ≤ (l+1:ℝ)*(2/sam) := by
      rw [← mul_div_assoc,le_div_iff₀ ps]
      linarith [Nat.lt_floor_add_one (sam*n),mul_le_mul_of_nonneg_right k ps.le]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (l+1:ℝ))
    rw [pow_succ',← mul_assoc]
    exact u.trans ((mul_le_mul t v (totalPos _ _ _) (by positivity)).trans_eq (by ring))

theorem halfLeft (R : Flags n) (h : R.card ≤ ⌊sam*n/2⌋₊) :
    R.card+⌊sam/2*(n-R.card:ℕ)⌋₊ ≤ ⌊sam*n⌋₊ := by
  have hs : 0 < sam := by linarith [samHalfRange.1]
  have x := (Nat.le_floor_iff (by positivity : 0 ≤ sam*n/2)).mp h
  have t := Nat.floor_le (by positivity : 0 ≤ sam/2*(↑(n-R.card:ℕ):ℝ))
  apply (Nat.le_floor_iff (by positivity : 0 ≤ sam*n)).mpr
  rw [Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (show (↑(n-R.card:ℕ):ℝ) ≤ n by exact_mod_cast Nat.sub_le _ _) hs.le]

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}
    {A : LocalInput I L n2} {x : ℝ}

theorem halfDefect (B : StrictMax A) (cols : ColumnLaws I L) (sample : SampleScale n x)
    (a : OpeningScale n z) (h : R.card ≤ a.data.T)
    (k : ℕ) (hk : 0 < k) (eq : k = ⌊sam/2*(n-R.card:ℕ)⌋₊) :
    totalMean L R k ≤ sam^2/1024 := by
  have u := (fixedFromHeads sample cols B.small).1
  have s : A.B ≤ 1 := B.small.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num))
  have ih : R.card ≤ ⌊sam*n/2⌋₊ := h.trans ((Nat.le_succ _).trans a.length.2.1)
  have l := halfLeft R ih
  have v : ⌊sam*n⌋₊ ≤ n := Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity)
    (by linarith [samQuarter]))
  have t := totalMono L R hk (show k ≤ ⌊sam*n⌋₊-R.card by omega)
    (by rw [card_compl,Fintype.card_fin];omega)
  have g := fixedPins L R (⌊sam*n⌋₊-R.card) ih (by omega)
  have p : 0 < sam := by linarith [samHalfRange.1]
  apply (t.trans g).trans
  exact le_trans (mul_le_mul_of_nonneg_left (u.trans (mul_le_of_le_one_left
    (by positivity) s)) (by positivity)) (a.force R.card (by omega)).2
