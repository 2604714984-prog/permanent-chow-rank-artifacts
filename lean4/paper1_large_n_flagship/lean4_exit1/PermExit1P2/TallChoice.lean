module

public import PermExit1P2.TallTower
public import PermExit1P2.SamplingLaw

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Initial Filter
variable {a : HighScale src n b c d} {x : ℝ}

theorem minSample (w : prefixRoom n b c) : 100 ≤ c*n := by
  have h : 0 ≤ power n 3 4 := by unfold power;positivity
  have l : 0 ≤ power n 19 20 := by unfold power;positivity
  unfold prefixRoom at w
  exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) b]) w

theorem fraction (w : prefixRoom n b c) (r : 0 < c) (R : Flags n) :
    c/4*Rᶜ.card ≤ halfSample n c := by
  have e : (Rᶜ.card:ℝ) ≤ n := by exact_mod_cast (show Rᶜ.card ≤ n by simpa using card_le_univ Rᶜ)
  have h : (↑⌊c*n⌋₊:ℝ) ≤ 2*halfSample n c+1 := by
    exact_mod_cast (show ⌊c*n⌋₊ ≤ 2*halfSample n c+1 by unfold halfSample;omega)
  linarith [Nat.lt_floor_add_one (c*n),mul_le_mul_of_nonneg_left e r.le,minSample w]

theorem floorCoarse (n : ℕ) : ⌊1/32*(n:ℝ)⌋₊ = n/32 := by
  have h : 1/32*(n:ℝ) < (↑⌊1/32*(n:ℝ)⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have l := Nat.floor_le (by positivity : 0 ≤ 1/32*(n:ℝ))
  have u : n < 32*(⌊1/32*(n:ℝ)⌋₊+1) := by
    exact_mod_cast (show (n:ℝ) < 32*((↑⌊1/32*(n:ℝ)⌋₊:ℝ)+1) by linarith)
  have v : 32*⌊1/32*(n:ℝ)⌋₊ ≤ n := by
    exact_mod_cast (show (32:ℝ)*⌊1/32*(n:ℝ)⌋₊ ≤ n by linarith)
  omega

def usable (a : HighScale src n b c d) :=
  prefixRoom n b c ∧ 22*b ≤ a.prefix.drift ∧ (c=1/32 → 215040 ≤ a.constants.CH)

theorem uniform (src : P2NumericInterface) (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam) (x y : ℝ) :
    ∃ w : ℕ → HighConstants, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ d, ∀ _hd : oddDegree d, ∃ a : HighScale src n b c d,
        a.constants = w d ∧ usable a ∧ fitsWindow n b d (w d) := by
  have h : 0 < c := by rcases hc with e|e <;> linarith [samHalfRange.1]
  have p : (0:ℝ) < 215040 := by norm_num
  obtain ⟨i,hi,f⟩ := highUniform src hb hc (Or.inl rfl : oddDegree 3) p x y
  obtain ⟨j,hj,g⟩ := highUniform src hb hc (Or.inr rfl : oddDegree 5) p x y
  refine ⟨fun d => if d=3 then i else j,?_⟩
  filter_upwards [prefixEventually b h,f,g,windowReady b 3 i,windowReady b 5 j]
    with n w a u v z d hd
  obtain ⟨r,hr,dr⟩ := a
  obtain ⟨t,ht,dt⟩ := u
  rcases hd with rfl|rfl
  · exact ⟨r,hr,⟨w,(driftStar_bounds b x y).1.trans_eq dr.symm,fun _ => by rw [hr,hi]⟩,v⟩
  exact ⟨t,ht,⟨w,(driftStar_bounds b x y).1.trans_eq dt.symm,fun _ => by rw [ht,hj]⟩,z⟩

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}

theorem exceptionBound (u : usable a) (sample : SampleScale n x) (columns : ColumnLaws I L)
    (fail : ¬Test2 L) (mode : c=1/32 ∨ c=sam ∧ A.B < power n (-1) 8)
    (h : c/4*H.card ≤ 2*totalMean L R (halfSample n c))
    (cap : totalMean L R (halfSample n c) ≤ 4*w₀ L c) :
    (H.card:ℝ) ≤ a.constants.CH*log n ∧ (A.B < power n (-1) 8 → c=sam → H=∅) := by
  have sm (small : A.B < power n (-1) 8) (eq : c=sam) : H=∅ := by
    have z : w₀ L c ≤ 1/n := by
      rw [eq]
      exact (fixedFromHeads sample columns small).1.trans (A.smallError small)
    have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    apply card_eq_zero.mp
    by_contra ne
    have k : (1:ℝ) ≤ H.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ne
    have v : c/4 ≤ c/4*H.card := le_mul_of_one_le_right (div_nonneg (rate a).1.le (by norm_num)) k
    have l : c/4 ≤ 8/n := by linarith [show 8/(n:ℝ)=8*(1/n) by ring]
    linarith [(le_div_iff₀ hn).mp l,minSample u.1]
  refine ⟨?_,sm⟩
  have hl : 0 ≤ log n := by linarith [sample.logHuge]
  rcases mode with e|⟨e,s⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (u.2.2 e) hl)
    have g : w₀ L c ≤ 210*log n := by
      rw [w₀,e,floorCoarse]
      exact (coarseFailure sample L fail).2
    rw [e] at h cap g
    linarith
  rw [sm s e,card_empty,Nat.cast_zero]
  exact mul_nonneg a.odd.1.le hl
