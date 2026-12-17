module
public import PermPaper4Barriers.CurveB

/-! Explicit polynomial lifts for the degree-three Curve A batches. -/
open Finset MvPolynomial
open scoped Polynomial
noncomputable section
namespace PermPaper4Barriers.CurveA
open PermPaper4Barriers.Curve
@[expose] public section

variable {n : ℕ} (K : Type) [Field K]

def mask (n m : ℕ) : Signs n := fun i => m.testBit i.val

def triple (a b c : Fin n) (m : ℕ) : MvPolynomial (Fin n × Fin n) K[X] :=
  curveASlot K n (mask n m) a * curveASlot K n (mask n m) b * curveASlot K n (mask n m) c

def base (hn : 4 ≤ n) (a b c : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  X (⟨0, by omega⟩,a) * X (⟨0, by omega⟩,b) * X (⟨0, by omega⟩,c)

def singleRow (hn : 4 ≤ n) (r a b c : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  let z : Fin n := ⟨0, by omega⟩
  X (r,a) * X (z,b) * X (z,c) +
  X (z,a) * X (r,b) * X (z,c) +
  X (z,a) * X (z,b) * X (r,c)

def first (hn : 4 ≤ n) (a b c : Fin n) := singleRow K hn ⟨1, by omega⟩ a b c

def second (hn : 4 ≤ n) (a b c : Fin n) := singleRow K hn ⟨2, by omega⟩ a b c

def third (hn : 4 ≤ n) (a b c : Fin n) := singleRow K hn ⟨3, by omega⟩ a b c

def mixed (hn : 4 ≤ n) (a b c : Fin n) : MvPolynomial (Fin n × Fin n) K :=
  let z : Fin n := ⟨0, by omega⟩
  let x : Fin n := ⟨1, by omega⟩
  let y : Fin n := ⟨2, by omega⟩
  X (x,a) * X (y,b) * X (z,c) +
  X (x,a) * X (z,b) * X (y,c) +
  X (y,a) * X (x,b) * X (z,c) +
  X (z,a) * X (x,b) * X (y,c) +
  X (y,a) * X (z,b) * X (x,c) +
  X (z,a) * X (y,b) * X (x,c)

abbrev Poly (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n × Fin n) K[X]

def L (m : ℕ) (c : Fin n) : Poly K n := curveASlot K n (mask n m) c

def scale (d : ℕ) : K[X] := -2 * Polynomial.X^d

theorem L_zero (hn : 4 ≤ n) (m : ℕ) (c : Fin n) :
    residue (L K m c) = X (⟨0, by omega⟩,c) := by
  let z : Fin n := ⟨0, by omega⟩
  unfold residue L curveASlot
  rw [map_sum, sum_eq_single z]
  · simp [curveASign, curveAExp, z]
  · intro i _ hi
    have hp : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have hv : 0 < curveAExp n i := by
      unfold curveAExp
      simp only [hp, ↓reduceIte]
      positivity
    simp [zero_pow hv.ne']
  · simp

def step (u v : ℕ) (d : Fin n) : Prop :=
  (u = 0 ∧ v = 1 ∧ d.val = 1) ∨ (u = 0 ∧ v = 2 ∧ d.val = 2) ∨
  (u = 2 ∧ v = 3 ∧ d.val = 1) ∨ (u = 1 ∧ v = 3 ∧ d.val = 2) ∨
  (u = 3 ∧ v = 7 ∧ d.val = 3)

theorem sign_step {u v : ℕ} {d : Fin n} (h : step u v d) (i : Fin n) :
    curveASign (mask n v) i - curveASign (mask n u) i = if i = d then -2 else 0 := by
  have hd : 1 ≤ d.val ∧ d.val ≤ 3 := by unfold step at h; omega
  by_cases iz : i.val = 0
  · simp [curveASign,iz,show i ≠ d by omega]
  by_cases ih : 4 ≤ i.val
  · have hp : 2^3 ≤ 2^(i.val-1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hu : u < 2^(i.val-1) := by unfold step at h; omega
    have hv : v < 2^(i.val-1) := by unfold step at h; omega
    simp [curveASign,iz,mask,Nat.testBit_eq_false_of_lt hu,Nat.testBit_eq_false_of_lt hv,
      show i ≠ d by omega]
  simp only [curveASign,iz,↓reduceDIte,mask,Fin.ext_iff]
  change ((if v.testBit (i.val - 1) then -1 else 1 : ℤ) -
      (if u.testBit (i.val - 1) then -1 else 1 : ℤ)) =
      (if i.val = d.val then -2 else 0)
  have hi : i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases h with ⟨rfl,rfl,hd⟩ | ⟨rfl,rfl,hd⟩ | ⟨rfl,rfl,hd⟩ | ⟨rfl,rfl,hd⟩ | ⟨rfl,rfl,hd⟩ <;>
    rcases hi with h₁|h₁|h₁ <;> rw [h₁,hd] <;> decide

theorem L_step {u v : ℕ} {d : Fin n} (h : step u v d) (c : Fin n) :
    L K v c - L K u c = C (scale K (curveAExp n d)) * X (d,c) := by
  unfold L curveASlot
  rw [← sum_sub_distrib, sum_eq_single d]
  · rw [← sub_mul, ← map_sub, ← sub_mul, ← Int.cast_sub, sign_step h]
    simp [scale]
  · intro i _ hi
    rw [← sub_mul, ← map_sub, ← sub_mul, ← Int.cast_sub, sign_step h]
    simp [hi]
  · simp

/-- Divided first difference. The selected value of d is the changing row.
No inversion of the parameter is used inside the polynomial lattice. -/
def Q (a b c d : Fin n) (u v : ℕ) : Poly K n :=
  X (d,a) * L K v b * L K v c +
  L K u a * X (d,b) * L K v c +
  L K u a * L K u b * X (d,c)

theorem difference {d : Fin n} {u v : ℕ} (h : step u v d) (a b c : Fin n) :
    triple K a b c v - triple K a b c u =
      scale K (curveAExp n d) • Q K a b c d u v := by
  change L K v a * L K v b * L K v c - L K u a * L K u b * L K u c = _
  rw [MvPolynomial.smul_eq_C_mul]
  unfold Q
  linear_combination L K v b * L K v c * L_step K h a +
    L K u a * L K v c * L_step K h b + L K u a * L K u b * L_step K h c

theorem Q_zero (hn : 4 ≤ n) (a b c d : Fin n) (u v : ℕ) :
    residue (Q K a b c d u v) = singleRow K hn d a b c := by
  have he (m : ℕ) (i : Fin n) : MvPolynomial.map (Polynomial.evalRingHom (0:K)) (L K m i) =
      X (⟨0,by omega⟩,i) := L_zero K hn m i
  simp only [residue,Q,singleRow,map_add,map_mul,MvPolynomial.map_X,he]

/-- Divided mixed difference in rows 1 and 2. -/
def R (hn : 4 ≤ n) (a b c : Fin n) : Poly K n :=
  let x : Fin n := ⟨1, by omega⟩
  let y : Fin n := ⟨2, by omega⟩
  X (x,a) * X (y,b) * L K 3 c +
  X (x,a) * L K 1 b * X (y,c) +
  X (y,a) * X (x,b) * L K 3 c +
  L K 0 a * X (x,b) * X (y,c) +
  X (y,a) * L K 2 b * X (x,c) +
  L K 0 a * X (y,b) * X (x,c)

theorem R_zero (hn : 4 ≤ n) (a b c : Fin n) :
    residue (R K hn a b c) = mixed K hn a b c := by
  have he (m : ℕ) (i : Fin n) : MvPolynomial.map (Polynomial.evalRingHom (0:K)) (L K m i) =
      X (⟨0,by omega⟩,i) := L_zero K hn m i
  simp only [residue,R,mixed,map_add,map_mul,MvPolynomial.map_X,he]

theorem Q_difference (hn : 4 ≤ n) (a b c : Fin n) :
    Q K a b c ⟨1, by omega⟩ 2 3 - Q K a b c ⟨1, by omega⟩ 0 1 =
      scale K 2 • R K hn a b c := by
  let x : Fin n := ⟨1, by omega⟩
  let y : Fin n := ⟨2, by omega⟩
  have h₁ (i : Fin n) : L K 2 i - L K 0 i = C (scale K 2) * X (y,i) :=
    L_step K (show step 0 2 y by unfold step y; simp) i
  have h₂ (i : Fin n) : L K 3 i - L K 1 i = C (scale K 2) * X (y,i) :=
    L_step K (show step 1 3 y by unfold step y; simp) i
  rw [MvPolynomial.smul_eq_C_mul]
  unfold Q R
  linear_combination
    X (x,a) * L K 3 c * h₂ b + X (x,a) * L K 1 b * h₂ c +
    X (x,b) * L K 3 c * h₁ a + X (x,b) * L K 0 a * h₂ c +
    X (x,c) * L K 2 b * h₁ a + X (x,c) * L K 0 a * h₁ b

theorem mix_difference (hn : 4 ≤ n) (a b c : Fin n) :
    (triple K a b c 3 - triple K a b c 2) - (triple K a b c 1 - triple K a b c 0) =
      (scale K 1 * scale K 2) • R K hn a b c := by
  let d : Fin n := ⟨1, by omega⟩
  rw [difference K (show step 2 3 d by unfold step d; simp),
    difference K (show step 0 1 d by unfold step d; simp),
    ← smul_sub,Q_difference K hn,mul_smul]
  rfl

/-- With mask 7 in place of mask 3, the extra row-3 term is divisible by
one further power of the parameter. A factor 2 clears the scalar denominator. -/
def R7 (hn : 4 ≤ n) (a b c : Fin n) : Poly K n :=
  (2 : K[X]) • R K hn a b c - (Polynomial.X : K[X]) • Q K a b c ⟨3, by omega⟩ 3 7

theorem mix_difference7 (hn : 4 ≤ n) (a b c : Fin n) :
    (2 : K[X]) • ((triple K a b c 7 - triple K a b c 2) -
      (triple K a b c 1 - triple K a b c 0)) =
      (scale K 1 * scale K 2) • R7 K hn a b c := by
  let d : Fin n := ⟨3, by omega⟩
  have h : triple K a b c 7 - triple K a b c 3 = scale K 4 • Q K a b c d 3 7 :=
    difference K (show step 3 7 d by unfold step d; simp) a b c
  have he : (2 : K[X]) * scale K 4 = -((scale K 1 * scale K 2) * Polynomial.X) := by
    unfold scale
    ring
  rw [show (triple K a b c 7 - triple K a b c 2) - (triple K a b c 1 - triple K a b c 0) =
      (triple K a b c 7 - triple K a b c 3) +
        ((triple K a b c 3 - triple K a b c 2) - (triple K a b c 1 - triple K a b c 0)) by
      abel, h,mix_difference K hn, smul_add, ← mul_smul,he,neg_smul,add_comm,
    ← sub_eq_add_neg, R7,smul_sub,← mul_smul,← mul_smul,← mul_smul]
  rw [mul_comm (2 : K[X])]

theorem R7_zero (hn : 4 ≤ n) (a b c : Fin n) :
    residue (R7 K hn a b c) = (2:K) • mixed K hn a b c := by
  have he (p q : Poly K n) : residue (p - q) = residue p - residue q :=
    map_sub (MvPolynomial.map (Polynomial.evalRingHom (0 : K))) p q
  simp [R7,he,residue_scale,R_zero]

variable [CharZero K]

theorem scale_ne (d : ℕ) : scale K d ≠ 0 := by
  unfold scale
  exact mul_ne_zero (neg_ne_zero.mpr (by norm_num)) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {K} (S : Submodule (RatFunc K) (MvPolynomial (Fin n × Fin n) (RatFunc K)))

omit [CharZero K] in
theorem lift_scaled (p : Poly K n) {s : K[X]} (hs : s ≠ 0)
    (h : generic (s • p) ∈ S) : residue p ∈ special S := by
  rw [generic_scale] at h
  have he := S.smul_mem ((algebraMap K[X] (RatFunc K) s)⁻¹) h
  rw [smul_smul, inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hs),
    one_smul] at he
  exact Submodule.subset_span ⟨⟨p,he⟩,rfl⟩

theorem lift_step (hn : 4 ≤ n) (a b c d : Fin n) {u v : ℕ} (h : step u v d)
    (hu : generic (triple K a b c u) ∈ S)
    (hv : generic (triple K a b c v) ∈ S) : singleRow K hn d a b c ∈ special S := by
  rw [← Q_zero K hn a b c d u v]
  apply lift_scaled S _ (scale_ne K (curveAExp n d))
  rw [← difference K h, generic, map_sub]
  exact S.sub_mem hv hu

theorem lifts {n : ℕ} (K : Type) [Field K] [CharZero K] (hn : 4 ≤ n) (a b c : Fin n)
    (S : Submodule (RatFunc K) (MvPolynomial (Fin n × Fin n) (RatFunc K)))
    (h0 : generic (triple K a b c 0) ∈ S)
    (h1 : generic (triple K a b c 1) ∈ S)
    (h2 : generic (triple K a b c 2) ∈ S) :
    base K hn a b c ∈ special S ∧
    first K hn a b c ∈ special S ∧
    second K hn a b c ∈ special S ∧
    (generic (triple K a b c 3) ∈ S ∨ generic (triple K a b c 7) ∈ S →
      mixed K hn a b c ∈ special S) ∧
    (generic (triple K a b c 3) ∈ S → generic (triple K a b c 7) ∈ S →
      third K hn a b c ∈ special S) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have he : residue (triple K a b c 0) = base K hn a b c := by
      change residue (L K 0 a * L K 0 b * L K 0 c) = _
      unfold residue
      rw [map_mul,map_mul]
      exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (L_zero K hn 0 a) (L_zero K hn 0 b)) (L_zero K hn 0 c)
    rw [← he]
    exact Submodule.subset_span ⟨⟨triple K a b c 0,h0⟩,rfl⟩
  · exact lift_step S hn a b c ⟨1, by omega⟩ (by unfold step; simp) h0 h1
  · exact lift_step S hn a b c ⟨2, by omega⟩ (by unfold step; simp) h0 h2
  · rintro (h3|h7)
    · rw [← R_zero K hn a b c]
      apply lift_scaled S _ (mul_ne_zero (scale_ne K 1) (scale_ne K 2))
      rw [← mix_difference K hn, generic, map_sub, map_sub, map_sub]
      exact S.sub_mem (S.sub_mem h3 h2) (S.sub_mem h1 h0)
    · have hh : residue (R7 K hn a b c) ∈ special S := by
        apply lift_scaled S _ (mul_ne_zero (scale_ne K 1) (scale_ne K 2))
        rw [← mix_difference7 K hn, generic_scale, generic, map_sub, map_sub, map_sub]
        exact S.smul_mem _ (S.sub_mem (S.sub_mem h7 h2) (S.sub_mem h1 h0))
      rw [R7_zero] at hh
      have ht := (special S).smul_mem ((2:K)⁻¹) hh
      rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2:K) ≠ 0), one_smul] at ht
      exact ht
  · intro h3 h7
    exact lift_step S hn a b c ⟨3, by omega⟩ (by unfold step; simp) h3 h7

end
end PermPaper4Barriers.CurveA

