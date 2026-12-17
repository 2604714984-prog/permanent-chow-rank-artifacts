module
public import PermAllN.Wave93.Intersection
public import PermAllN.Wave93.Arms

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] {d : ℕ} (L : I → Parent K n) (P : Finset I) (Q : OpMatrix K n d)

abbrev output (j : ℕ) := (amp d (valley L P j)).map (matStep L Q j)
abbrev radical {d : ℕ} (j : ℕ) := amp d (interRoot L P (j+1))

def rankTo (j : ℕ) := cost (output L P Q j) (radical L P (d := d) j)
def extra (j : ℕ) := cost (radical L P (d := d) j) (output L P Q j)
def loss (j : ℕ) := finrank K (ker ((matStep L Q j).domRestrict (amp d (valley L P j))))

theorem rank_balance (j : ℕ) :
    d * tailW L P (j+1) + rankTo L P Q j + loss L P Q j =
    d * tailW L P j + d * residual L P (j+1) + extra L P Q j := by
  let Y := output L P Q j
  let R := radical L P (d := d) j
  have a : finrank K Y + loss L P Q j = d * tailW L P j := by
    unfold Y output loss
    rw [← range_domRestrict,finrank_range_add_finrank_ker,amp_dim]
  have b : finrank K R + d * residual L P (j+1) = d * tailW L P (j+1) := by
    have e : tailM L P (j+1) + residual L P (j+1) = tailW L P (j+1) := by
      unfold residual; have := (prefix_order L P (j+1)).2; omega
    rw [← e,mul_add]
    unfold R radical
    rw [amp_dim]
  have c : rankTo L P Q j + finrank K R = finrank K ↥(Y ⊔ R) := cost_add Y R
  have e : extra L P Q j + finrank K Y = finrank K ↥(Y ⊔ R) := by
    rw [sup_comm]; exact cost_add R Y
  omega

variable [CharZero K] {w : I → K} {L}

theorem tail_start (h : TrueTable w L) (P : Finset I) :
    tailW L P 0 = residual L P 0 := by
  have he := start_width h 0 (by decide)
  have := prefix_equations h P 0
  omega

def deltaSum (L : I → Parent K n) (P : Finset I) (Q : OpMatrix K n d) (e : ℕ) : ℤ :=
  (∑ j ∈ Finset.range (e+1), ((d * residual L P j : ℕ) : ℤ)) -
    ∑ j ∈ Finset.range e, (rankTo L P Q j : ℤ)

def net (L : I → Parent K n) (P : Finset I) (Q : OpMatrix K n d) (e : ℕ) : ℤ :=
  ∑ j ∈ Finset.range e, ((extra L P Q j : ℤ) - loss L P Q j)

theorem tail_eq (h : TrueTable w L) (e : ℕ) :
    ((d * tailW L P e : ℕ) : ℤ) = deltaSum L P Q e + net L P Q e := by
  induction e with
  | zero => simp [deltaSum,net,tail_start h]
  | succ e ih =>
    unfold deltaSum net at *
    rw [sum_range_succ _ (e+1),sum_range_succ (fun j => (rankTo L P Q j : ℤ)) e,
      sum_range_succ (fun j => ((extra L P Q j : ℤ) - loss L P Q j)) e]
    have := rank_balance L P Q e
    omega

def price (n : ℕ) (f : ℕ → ℕ) : ℕ → ℚ :=
  Nat.twoStepInduction (motive := fun _ => ℚ) (f 0 / (n.choose 0 : ℚ))
    (f 1 / (n.choose 1 : ℚ)) (fun j a _ => a + f (j+2) / (n.choose (j+2) : ℚ))

theorem price_eq (h : TrueTable w L) (P : Finset I) (e : ℕ) (he : e ≤ n) :
    price n (fun j => a L P j - b L P j) e + price n (residual L P) e =
    (arm n.choose e : ℚ) := by
  have h₁ (j : ℕ) (hj : j ≤ n) :
      ((a L P j - b L P j : ℕ) : ℚ) / n.choose j + (residual L P j : ℚ) / n.choose j =
        (n.choose j : ℚ) := by
    have e₁ := (prefix_equations h P j).2.1
    have e₂ := (prefix_order L P j).1
    have eq : a L P j - b L P j + residual L P j = n.choose j ^ 2 := by omega
    rw [← add_div,← Nat.cast_add,eq,Nat.cast_pow,pow_two]
    exact mul_div_cancel_right₀ _ (by exact_mod_cast (Nat.choose_pos hj).ne')
  have hs (f : ℕ → ℕ) (j : ℕ) :
      price n f (j+2) = price n f j + f (j+2) / (n.choose (j+2) : ℚ) := rfl
  induction e using Nat.twoStepInduction with
  | zero => exact h₁ 0 he
  | one => exact h₁ 1 he
  | more j ih _ =>
    rw [hs,hs,add_add_add_comm,ih (by omega),h₁ _ he,arm_add,Nat.cast_add]


theorem matrix_sum (h : TrueTable w L) (e : ℕ) :
    (d : ℚ) * width L e = d * (a L P e : ℚ) + (deltaSum L P Q e : ℚ) + net L P Q e := by
  have ht := congrArg (Int.cast : ℤ → ℚ) (tail_eq P Q h e)
  simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Int.cast_add] at ht
  rw [(prefix_equations h P e).1,Nat.cast_add,mul_add,ht,add_assoc]

/-- Scaled transfer on the quotient by the prefix kernel, for any matrix of
physical linear operators over K. The two terms in each sum use the same P. -/
theorem KStar_prefix (h : TrueTable w L) (hn : 2 ≤ n) {k l : ℕ} (hk : k+l=n) :
    let D := (n.choose k : ℚ)
    let G₀ := ((2^(n-1) : ℕ) : ℚ)
    let c := fun j => a L P j - b L P j
    let u := residual L P
    (d : ℚ) * (width L k + (width L l : ℚ) - D*(G₀+D)) =
      d * (a L P k + (a L P l : ℚ) - D*(price n c k + price n c l)) +
      ((deltaSum L P Q k : ℚ) + deltaSum L P Q l -
        d * D * (price n u k + price n u l)) +
      ((net L P Q k : ℚ) + net L P Q l) := by
  intro D G₀ c u
  have he : price n c k + price n c l + (price n u k + price n u l) = G₀+D := by
    rw [add_add_add_comm,show price n c k + price n u k = _ from price_eq h P k (by omega),
      show price n c l + price n u l = _ from price_eq h P l (by omega),
      ← Nat.cast_add,arm_pair (by omega : 1 ≤ n) hk,Nat.cast_add]
  rw [← he,mul_sub,mul_add (d : ℚ),matrix_sum P Q h k,matrix_sum P Q h l]
  ring

end PermAllN.Wave93
