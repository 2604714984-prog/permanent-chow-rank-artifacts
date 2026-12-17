module

public import PermExit1.F3LargeCross

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge
universe u

variable {K : Type*} [Field K] {n d : ℕ} {L : Parent K n}

theorem densityFromCount {n2 : 2 ≤ n} (large : Classical.choose rationalZ.2 ≤ n)
    (dd : d ∈ ({3,5} : Finset ℕ)) (hd : d ≤ n) (r : ℕ) (nr : n ≤ 16384*r)
    (count : r^d ≤ finrank K (range (sourceRead L n2 d hd)) * (d*d)^d) :
    etaZ * (n:ℚ)^d ≤ finrank K (absorbers L n2 d) := by
  have gap := ((Classical.choose_spec rationalZ.2).2 n large).2 d dd
  have loss := sourceLoss L n2 hd
  let m := finrank K (range (sourceRead L n2 d hd))
  have left : (m : ℚ) + (n.choose d : ℚ) ≤
      (finrank K (absorbers L n2 d) : ℚ) + ((n+d-1).choose d : ℚ) := by
    exact_mod_cast loss
  have b : n^d ≤ 16384^d * (m * (d*d)^d) :=
    (Nat.pow_le_pow_left nr d).trans ((mul_pow 16384 r d).le.trans
      (Nat.mul_le_mul_left _ count))
  have br : (n:ℚ)^d ≤ 16384^d * (m * ((d:ℚ)*d)^d) := by exact_mod_cast b
  have key : 2*etaZ*(n:ℚ)^d ≤ m := by
    have zero : (0:ℚ) ≤ m := by positivity
    simp only [mem_insert,mem_singleton] at dd
    rcases dd with rfl | rfl <;> norm_num [etaZ] at br ⊢ <;> linarith
  linarith

theorem denseAbsorber [CharZero K] (L : Parent K n) (n2 : 2 ≤ n)
    (large : Classical.choose rationalZ.2 ≤ n) (wide : n ≤ 16*width L (by omega)) :
    ∃ d ∈ ({3,5} : Finset ℕ), etaZ * (n:ℚ)^d ≤ finrank K (absorbers L n2 d) := by
  have big := ((Classical.choose_spec rationalZ.2).2 n large).1
  let S := leaders (factorSpace L)
  have nw : n ≤ 16*S.card := wide.trans (Nat.mul_le_mul_left 16 (enoughPivots L _))
  by_cases small : ∀ i j, 8*(crossSet S i j).card < 7*S.card
  · let r := S.card / 512
    have hr : 512*r ≤ S.card := Nat.mul_div_le _ _
    have nr : n ≤ 16384*r := by unfold r;omega
    by_cases h : twinHeavy S r
    · obtain ⟨o,i,j,ij,hi,hj⟩ := h
      exact ⟨5,by simp,densityFromCount (d := 5) large (by simp) (by omega) r nr
        (heavyBound (L := L) n2 (by omega) o i j ij r hi hj)⟩
    · exact ⟨3,by simp,densityFromCount (d := 3) large (by simp) (by omega) r nr
        (matchBound L n2 (by omega) r S rfl h small hr)⟩
  · push Not at small
    obtain ⟨i,j,h⟩ := small
    exact ⟨5,by simp,wideCross L n2 (by omega) big wide i j h⟩

local infixl:70 " ⋆ₛ " => convolve

/-- The constants precede the field. W and all its powers use the same
    square-zero multiplication, including the degree zero unit. -/
theorem absorb13_15 :
    let N := Classical.choose rationalZ.2
    ∀ (F : Type u) [Field F] [CharZero F], ∀ n, ∀ hn : N ≤ n, ∀ L : Parent F n,
      let n2 : 2 ≤ n := (Classical.choose_spec rationalZ.2).1.trans hn
      n ≤ 16 * width L (by omega) →
      ∃ d ∈ ({3,5} : Finset ℕ), ∃ Z : Space F n d,
        etaZ * (n:ℚ)^d ≤ finrank F Z ∧
        graded Z ⋆ₛ lineSpace L (by omega) ≤ slotPower (graded (J_i L n2)) ((d+1)/2) ∧
        ∀ b ≥ 3, ∀ k : ℕ,
          let D := (b+1)*d+1+2*k
          let q := (b+1)*((d+1)/2)+k
          let W := slotPower (graded Z) (b+1) ⋆ₛ lineSpace L (by omega) ⋆ₛ
            slotPower (graded (J_i L n2)) k
          W ⋆ₛ slotPower (lineSpace L (by omega)) b ≤ slotPower (graded (J_i L n2)) q ∧
            2*q = D+b := by
  intro N F _ _ n hn L n2 wide
  obtain ⟨d,dd,h⟩ := denseAbsorber L n2 hn wide
  exact ⟨d,dd,absorbers L n2 d,h,absorberBase L n2 d,
    fun b _ k ↦ absorptionPowers _ _ _ d dd (absorberBase L n2 d) b k⟩

end PermExit1.F3
