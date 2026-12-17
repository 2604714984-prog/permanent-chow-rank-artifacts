module

public import PermExit1P2.Modal
public import PermExit1P2.RankWeight
public import PermExit1P2.TreeBound

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

variable {x : ℝ}

theorem SampleScale.central (a : SampleScale n x) {j : ℕ} (h : window n j) :
    49/100 ≤ (j:ℝ)/n ∧ (j:ℝ)/n ≤ 51/100 := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by have := a.head.1;omega)
  have g : 2000 ≤ power n 1 4 := by
    rw [power,Real.rpow_def_of_pos hn]
    linarith [Real.add_one_le_exp (log n*(1/4)),a.logHuge]
  have e : power n 3 4*power n 1 4 = n := by
    rw [power,power,← Real.rpow_add hn]
    norm_num
  have p : 0 ≤ power n 3 4 := by unfold power;positivity
  have d := mul_le_mul_of_nonneg_left g p
  rw [e] at d
  have b := Real.add_one_le_exp (log n)
  rw [exp_log hn] at b
  rw [le_div_iff₀ hn,div_le_iff₀ hn]
  obtain ⟨u,v⟩ := abs_le.mp h
  constructor <;> linarith [a.logHuge]

theorem modalBound {j : ℕ} (hj : j ≤ n) (hn : (1:ℝ) ≤ n) (D : ℝ) (hd : 0 ≤ D)
    {p : ℝ} (hp : 0 ≤ p) (hq : p < 1) (eq : n*p=(j:ℝ))
    (h : p^j*(1-p)^(n-j)*D ≤ ((n:ℝ)+1)^(-14:ℤ)) :
    D/n.choose j ≤ (n:ℝ)^(-12:ℤ) := by
  have hc : (0:ℝ)<n.choose j := by exact_mod_cast Nat.choose_pos hj
  have hn' : (0:ℝ)<n := by linarith
  have a := mul_le_mul_of_nonneg_right (modalMass hp hq hj eq) hd
  rw [div_le_iff₀ hc]
  unfold binTerm at a
  apply le_trans (b:=((n:ℝ)+1)*((n:ℝ)+1)^(-14:ℤ)*n.choose j)
  · linarith only [a,mul_le_mul_of_nonneg_right h (by positivity :
      0 ≤ ((n:ℝ)+1)*n.choose j)]
  apply mul_le_mul_of_nonneg_right _ hc.le
  rw [zpow_neg,zpow_neg,zpow_ofNat,zpow_ofNat,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^12 := by gcongr;linarith
    _ = ((n:ℝ)+1)^13 := by ring
    _ ≤ ((n:ℝ)+1)^14 := pow_le_pow_right₀ (by linarith) (by decide)

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n}

def SmallAll (_A : LocalInput I L n2) :=
  ∀ j : ℕ, window n j → density (I.phi L j) ≤ (n:ℝ)^(-12:ℤ)

theorem coarseSuccess (a : SampleScale n x) (laws : ColumnLaws I L)
    (test : Test2 L) (j : ℕ) (hj : window n j) :
    density (I.phi L j) ≤ (n:ℝ)^(-12:ℤ) := by
  let q := (j:ℝ)/n
  let p := 1-q
  let z := 1-q/p
  obtain ⟨h₁,h₂⟩ := a.central hj
  change 49/100 ≤ q at h₁
  change q ≤ 51/100 at h₂
  have hp : 49/100 ≤ p := by unfold p;linarith
  have hu : p ≤ 1 := by unfold p;linarith
  have h : 0 < p := by linarith
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by have := a.head.1;omega)
  have hn' : (0:ℝ)<n := by linarith
  have he : 1-p+p*z=p := by
    unfold z
    rw [mul_sub,mul_one,mul_div_cancel₀ _ h.ne']
    unfold p
    ring
  have hz : |z| ≤ 1/2 := by
    have u : q/p ≤ 3/2 := (div_le_iff₀ h).mpr (by unfold p;linarith)
    have v : 1/2 ≤ q/p := (le_div_iff₀ h).mpr (by unfold p;linarith)
    unfold z
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hj' : j ≤ n := by
    have eq : (j:ℝ) ≤ n := (div_le_one hn').mp (h₂.trans (by norm_num))
    exact_mod_cast eq
  have g := rankWeight L ∅ univ (by simp) h.le hu he (laws.system j hj')
  rw [card_univ,Fintype.card_fin,show 1-p=q by unfold p;ring] at g
  exact modalBound hj' hn _ (by unfold dim;positivity) (by linarith : 0 ≤ q)
    (by linarith) (mul_div_cancel₀ _ hn'.ne') (g.trans ((enumMoment L hp hu hz).trans test))

theorem part2_1 (A : LocalInput I L n2) (a : SampleScale n x) (laws : ColumnLaws I L) :
    (Test2 L → SmallAll A) ∧
    (¬Test2 L → (n:ℝ)/10 < dim (slotSpan L univ) ∧ totalMean L ∅ (n/32) ≤ 210*log n) ∧
    (A.B < power n (-1) 8 →
      totalMean L ∅ ⌊sam*n⌋₊ ≤ A.B*(n:ℝ)^(-100:ℤ) ∧
      (∀ S : Finset (Fin n), sam*S.card/2 ≤ dim (slotSpan L S)) ∧
      forcedMean L ∅ x ≤ a.error ∧
      ∀ R : Finset (Fin n), forcedMean L R x ≤ (x^R.card)⁻¹*a.error) := by
  refine ⟨fun ht j hj => coarseSuccess a laws ht j hj,coarseFailure a L,?_⟩
  intro small
  obtain ⟨h₁,h₂⟩ := fixedFromHeads a laws small
  exact ⟨h₁,h₂,fixedAndForced a L (raisedEncounter a laws small)⟩
