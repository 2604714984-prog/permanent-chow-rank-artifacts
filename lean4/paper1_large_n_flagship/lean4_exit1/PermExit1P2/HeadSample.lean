module

public import PermExit1P2.Encounter
public import PermExit1P2.Completion

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

theorem depRange (L : Parent K n) (T : Finset (Fin n)) :
    dependentEvent L T ∈ Set.Icc (0:ℝ) 1 := by
  unfold dependentEvent
  split <;> constructor <;> norm_num

theorem depMono (L : Parent K n) (S : Finset (Fin n)) {k j : ℕ}
    (le : k ≤ j) (hj : j ≤ S.card) :
    fixedMean S (dependentEvent L) k ≤ fixedMean S (dependentEvent L) j := by
  induction j, le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    apply (ih (by omega)).trans
    have he : ∑ i ∈ S, fixedMean (S.erase i) (dependentEvent L) j =
        S.card*fixedMean S (dependentEvent L) j := by
      cases j with
      | zero => simp [fixedMean]
      | succ j => exact meanErase S _ j hj
    have hp : (0:ℝ)<S.card := by exact_mod_cast (show 0<S.card by omega)
    apply le_of_mul_le_mul_left _ hp
    rw [← he,← averagePins S _ j hj]
    refine sum_le_sum fun i _ => fixedOrder _ _ ?_
    intro T _
    unfold dependentEvent
    split
    · next h => rw [ite_eq_left (h.trans_le (nullityInsert _ _ _))]
    · split <;> norm_num

theorem depBernUpper (L : Parent K n) {r : ℕ} (hr : r ≤ n) {p : ℝ}
    (hp : 0 ≤ p) (hq : p ≤ 1) :
    bernOver univ p (dependentEvent L) ≤ fixedMean univ (dependentEvent L) r +
      binEvent n p (r < ·) := by
  let S : Finset (Fin n) := univ
  let c := fixedMean S (dependentEvent L) r
  have he : S.card = n := by simp [S]
  have hc : 0 ≤ c := div_nonneg (sum_nonneg fun T _ => (depRange L T).1) (by positivity)
  have a := bernConst S p c
  rw [bernLayers] at a
  change bernOver S p _ ≤ c + _
  rw [bernLayers,← a,show binEvent n p (r < ·) = binEvent S.card p (r < ·) by rw [he],binEvent,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [fixedUnit S j hj' c]
  have h := sub_nonneg.mpr hq
  split
  · have g := (fixedOrder S j (F:=dependentEvent L) (G:=fun _ => 1)
      fun T _ => (depRange L T).2).trans_eq (fixedUnit S j hj' 1)
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_of_le_one_right (by positivity) g)
  · next e =>
    rw [add_zero]
    exact mul_le_mul_of_nonneg_left (depMono L S (le_of_not_gt e) (by omega)) (by positivity)

theorem binSmallTail (n : ℕ) :
    binEvent n (1/256) (n/4 < ·) ≤ ((2:ℝ)^n)⁻¹ := by
  let S : Finset (Fin n) := univ
  have e : S.card = n := by simp [S]
  have h := bernTail S (1/256) (n/4+1)
  rw [e] at h
  have he : binEvent n (1/256) (n/4 < ·) = binEvent n (1/256) (n/4+1 ≤ ·) := by
    unfold binEvent
    apply sum_congr rfl
    intro i _
    split <;> split <;> first | rfl | omega
  rw [he,← h,bernOver]
  calc
    _ ≤ ∑ _T ∈ S.powerset, ((2:ℝ)^(n+n))⁻¹ := by
      refine sum_le_sum fun T _ => ?_
      split
      · next ht =>
        rw [mul_one]
        apply le_trans (mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (by norm_num) (by norm_num)))
        rw [one_div,inv_pow,show (256:ℝ) = 2^8 by norm_num,← pow_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
      · rw [mul_zero];positivity
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset,e,pow_add]
      push_cast
      field_simp

theorem depDichotomy (L : Parent K n) (_n2 : 2 ≤ n) :
    (∀ T : Finset (Fin n), T.card ≤ n/4 → nullity L T = 0) ∨
    bernOver univ (1/256) (dependentEvent L) ≤ 2*fixedMean univ (dependentEvent L) (n/4) := by
  by_cases h : ∀ T : Finset (Fin n), T.card ≤ n/4 → nullity L T = 0
  · exact Or.inl h
  right
  push Not at h
  obtain ⟨T,ht,he⟩ := h
  have hp : 0 < nullity L T := lt_of_le_of_ne (nullityNonneg _ _) (Ne.symm he)
  have t : T ∈ (univ : Finset (Fin n)).powersetCard T.card :=
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  have le := single_le_sum (f:=dependentEvent L) (fun U _ => (depRange L U).1) t
  rw [show dependentEvent L T = 1 by simp [dependentEvent,hp]] at le
  have g := depMono L univ ht (by simp;omega)
  have a : ((2:ℝ)^n)⁻¹ ≤ fixedMean univ (dependentEvent L) T.card := by
    rw [fixedMean,card_univ,Fintype.card_fin,← one_div]
    exact div_le_div₀ (by linarith) le (by exact_mod_cast Nat.choose_pos (by omega))
      (by exact_mod_cast Nat.choose_le_two_pow n T.card)
  linarith only [a,g,binSmallTail n,depBernUpper L (p:=1/256) (Nat.div_le_self n 4)
    (by norm_num) (by norm_num)]

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {x : ℝ}

theorem LocalInput.headWindow (A : LocalInput I L n2) (i : Fin 2) :
    window n (n-A.heads i) := by
  have h : n/2 ≤ A.heads i + headOffset n := (A.least i).1.1
  have g := (A.legal i).2
  have e := A.near i
  rw [abs_le] at e
  have a : (n:ℝ) ≤ 2*(A.heads i:ℝ)+2*(headOffset n:ℝ)+1 :=
    by exact_mod_cast (show n ≤ 2*A.heads i+2*headOffset n+1 by omega)
  have b : 2*(A.heads i:ℝ) ≤ n :=
    by exact_mod_cast (show 2*A.heads i ≤ n by omega)
  have p : 0 ≤ 4*power n 3 4 := by unfold power; positivity
  have q : (headOffset n:ℝ) < 4*power n 3 4 + 1 := Nat.ceil_lt_add_one p
  unfold window
  rw [Nat.cast_sub (A.head_le i),abs_le]
  constructor <;> linarith

theorem headEncounter (A : LocalInput I L n2) (laws : ColumnLaws I L)
    (a : SampleScale n x) {r : ℕ} (hr : r ≤ A.heads 0) :
    fixedMean univ (dependentEvent L) r ≤ 8*A.B := by
  let j := A.heads 0
  let k := n-j
  let O := I.outer L j (A.head_le 0)
  have hj : j ≤ n := A.head_le 0
  have h₀ : nullity L ∅ = 0 := by
    unfold nullity slotSpan
    rw [coe_empty,Set.image_empty,span_empty]
    simp [dim]
  have d := fixedEncounter n univ ∅ k r (by simp) (by unfold k j;omega) h₀
    (laws.system k (Nat.sub_le _ _))
  simp only [empty_union,show n.choose k=n.choose j from Nat.choose_symm hj] at d
  have e : dim O+dim (I.phi L k) = n.choose j := laws.pairing j hj
  have f : (dim (I.phi L j ⊓ O)+dim O)/(2*(n.choose j:ℝ)) ≤ A.B := by
    unfold LocalInput.B
    rw [Fin.sum_univ_two]
    apply le_add_of_nonneg_right
    unfold dim
    positivity
  have hc : (0:ℝ)<n.choose j := by exact_mod_cast Nat.choose_pos hj
  rw [div_le_iff₀ (by positivity)] at f
  have g : 1-dim (I.phi L k)/n.choose j ≤ 2*A.B := by
    rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hc]
    linarith only [e,f,show 0 ≤ dim (I.phi L j ⊓ O) by unfold dim; positivity]
  have p : 7/16 ≤ (k:ℝ)/n := (a.head.2 _ (A.headWindow 0)).1
  have nn : 0 ≤ fixedMean univ (dependentEvent L) r :=
    div_nonneg (sum_nonneg fun T _ => (depRange L T).1) (by positivity)
  linarith only [d.trans g,nn,mul_le_mul_of_nonneg_right p nn]
