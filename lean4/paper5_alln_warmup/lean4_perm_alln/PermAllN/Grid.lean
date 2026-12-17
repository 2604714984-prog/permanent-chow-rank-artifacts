module
public import PermAllN.String

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Grid
variable {K I : Type*} [Field K] [Fintype I] [DecidableEq I]

def wt (a : I → ℕ) := ∑ i, a i
def inc (a : I → ℕ) (i : I) := a + Pi.single i 1
def dec (a : I → ℕ) (i : I) := a - Pi.single i 1

@[simp] theorem wt_inc (a : I → ℕ) (i : I) : wt (inc a i) = wt a + 1 := by
  simp [wt, inc, sum_add_distrib, Pi.single_apply]

def up (K I : Type*) [Field K] [Fintype I] [DecidableEq I] : Endo K (I → ℕ) where
  toFun f a := ∑ i, f (inc a i)
  map_add' f g := by funext a; simp [sum_add_distrib]
  map_smul' c f := by funext a; simp [mul_sum]

def down (K : Type*) [Field K] (b : I → ℕ) : Endo K (I → ℕ) where
  toFun f a := ∑ i, (a i:K) * ((b i:K)+1-a i) * f (dec a i)
  map_add' f g := by funext a; simp [mul_add, sum_add_distrib]
  map_smul' c f := by funext a; simp [mul_sum, mul_left_comm]

omit [Fintype I] in
theorem cross (b a : I → ℕ) (f : (I → ℕ) → K) (i j : I) :
    (inc a i j:K) * ((b j:K)+1-inc a i j) * f (dec (inc a i) j) =
    (a j:K) * ((b j:K)+1-a j) * f (inc (dec a j) i) +
    if i = j then ((b j:K)-2*a j) * f a else 0 := by
  by_cases h : i = j
  · subst i
    have he : dec (inc a j) j = a := by funext l; simp [inc, dec]
    rw [he, ite_eq_left rfl, show inc a j j = a j + 1 by simp [inc]]
    by_cases hz : a j = 0
    · simp [hz]
    have he' : inc (dec a j) j = a := by
      funext l
      by_cases hl : l = j
      · subst l; simp [inc, dec]; omega
      · simp [inc, dec, hl]
    rw [he', Nat.cast_add, Nat.cast_one]
    ring
  · have he : dec (inc a i) j = inc (dec a j) i := by
      funext l
      by_cases hl : l = j
      · subst l; simp [inc, dec, Ne.symm h]
      · simp [inc, dec, Pi.single_apply, hl]
    rw [he, ite_eq_right h, add_zero, show inc a i j = a j by simp [inc, Ne.symm h]]

def weight (b a : I → ℕ) : ℤ := (wt b:ℤ) - 2*wt a

theorem ladder (b : I → ℕ) : Ladder (up K I) (down K b) (weight b) := by
  constructor
  · intro f a
    change (∑ i, ∑ j, (inc a i j:K) * ((b j:K)+1-inc a i j) * f (dec (inc a i) j)) =
      (∑ j, (a j:K) * ((b j:K)+1-a j) * (∑ i, f (inc (dec a j) i))) + _
    rw [sum_comm]
    simp_rw [cross b a f, sum_add_distrib, ← mul_sum]
    simp [weight, wt, mul_sum, mul_assoc]
    rw [← sum_mul, sum_sub_distrib]
  · intro f a
    change (∑ i, (weight b (inc a i):K) * f (inc a i)) =
      _ * (∑ i, f (inc a i))
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show weight b (inc a i) = weight b a - 2 by simp [weight]; omega]
    push_cast
    rfl

theorem down_stable (b : I → ℕ) (g : (I → ℕ) → K)
    (hg : ∀ c, g c ≠ 0 → c ≤ b) : ∀ c, down K b g c ≠ 0 → c ≤ b := by
  intro c h i
  by_contra hi
  have hi' : b i < c i := Nat.lt_of_not_ge hi
  apply h
  change (∑ j, (c j:K) * ((b j:K)+1-c j) * g (dec c j)) = 0
  refine sum_eq_zero fun j _ => ?_
  by_cases h0 : g (dec c j) = 0
  · rw [h0, mul_zero]
  have hh := hg _ h0 i
  by_cases he : i = j
  · subst j
    simp [dec] at hh
    rw [show c i = b i + 1 by omega, Nat.cast_add, Nat.cast_one, sub_self, mul_zero, zero_mul]
  · simp [dec, he] at hh
    omega

def BoxRule (K I : Type*) [Field K] [Fintype I] [DecidableEq I] : Prop :=
  ∀ (b : I → ℕ) (f : (I → ℕ) → K), (∀ a, f a ≠ 0 → a ≤ b) →
    (∀ a, ∑ i, f (inc a i) = 0) → ∀ a, f a ≠ 0 → 2*wt a ≤ wt b

theorem box [CharZero K] (b : I → ℕ) (f : (I → ℕ) → K)
    (hf : ∀ a, f a ≠ 0 → a ≤ b) (hz : ∀ a, ∑ i, f (inc a i) = 0)
    (a : I → ℕ) (ha : f a ≠ 0) : 2*wt a ≤ wt b := by
  let P := fun g : (I → ℕ) → K => ∀ c, g c ≠ 0 → c ≤ b
  have stable (g) (hg : P g) : P (down K b g) := down_stable b g hg
  have nil (g) (hg : P g) (j : ℕ) (hj : wt b < j) : (up K I ^ j) g = 0 := by
    suffices key : ∀ d : ℕ, ∀ c, wt b < wt c + d → (up K I ^ d) g c = 0 from
      funext fun c => key j c (by omega)
    intro d
    induction d with
    | zero =>
      intro c hc
      change g c = 0
      by_contra ne
      have : wt c ≤ wt b := sum_le_sum fun i _ => hg c ne i
      omega
    | succ d ih =>
      intro c hc
      rw [pow_succ', mul_apply_eq_comp]
      exact sum_eq_zero fun i _ => ih (inc c i) (by rw [wt_inc]; omega)
  have hh := (ladder (K := K) b).height P stable (wt b) nil 0 f hf
    (by rw [pow_one]; exact funext hz) a ha
  unfold weight at hh
  omega

/-- Split the tensor of strings into parity subgrids.
Only the exceptional odd string can cost one unit in doubled weight. -/
theorem split_box (rule : BoxRule K I) (o : I) (l : I → ℕ)
    (hl : ∀ i, i ≠ o → l i % 2 = 0) (f : (I → ℕ) → K)
    (hf : ∀ a, f a ≠ 0 → a ≤ l) (hz : ∀ a, ∑ i, f (inc (inc a i) i) = 0)
    (a : I → ℕ) (ha : f a ≠ 0) : 2*wt a ≤ wt l + 1 := by
  let p := fun i => a i % 2
  let d := fun i => a i / 2
  let b := fun i => (l i - p i) / 2
  let r := fun (c : I → ℕ) i => 2*c i + p i
  have hr : r d = a := by funext i; exact Nat.div_add_mod _ _
  have hg (c) (h : f (r c) ≠ 0) : c ≤ b := by
    intro i
    have h' : r c i ≤ l i := hf _ h i
    unfold r at h'
    change c i ≤ b i
    unfold b
    omega
  have hu (c) : ∑ i, f (r (inc c i)) = 0 := by
    rw [← hz (r c)]
    refine sum_congr rfl fun i _ => congrArg f ?_
    funext j
    simp only [r, inc, Pi.add_apply]
    omega
  have hbox := rule b (fun c => f (r c)) hg hu d (by rwa [hr])
  have hp : 2 * wt b + 2 * wt p ≤ wt l + 1 := by
    have hsum : (∑ i, (2*b i + 2*p i)) ≤ ∑ i, (l i + if i = o then 1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      have h : a i ≤ l i := hf a ha i
      unfold b p
      by_cases he : i = o
      · rw [ite_eq_left he]; omega
      · rw [ite_eq_right he]
        have := hl i he
        omega
    simpa [wt, sum_add_distrib, ← mul_sum] using hsum
  have he : wt a = 2*wt d + wt p := by
    conv_lhs => rw [← hr]
    simp [wt, r, sum_add_distrib, mul_sum]
  omega

end Grid
end PermAllN
