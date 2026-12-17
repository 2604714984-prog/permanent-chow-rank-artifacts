module

public import PermExit1.F3Wedge

@[expose] public section
noncomputable section
namespace PermExit1.F3
open MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} (P : Parent K n) (n2 : 2 ≤ n)

/-- Above the last slot layer even the unmarked product vanishes. -/
def vanishes (j : ℕ) (f : Op K n 1) (q : Poly K n) :=
  q.IsHomogeneous j ∧ (∀ h : j ≤ n, word P n2 j h f q = 0) ∧ (n < j → slotMap P q = 0)

theorem allGrades (j : ℕ) (f : Op K n 1) (q : Poly K n) (hq : q.IsHomogeneous j)
    (h : ∀ hj : j ≤ n, word P n2 j hj f q = 0) : vanishes P n2 j f q :=
  ⟨hq,h,fun hj ↦ noGrade P hj ⟨q,hq⟩⟩

theorem minorDegree (o : Bool) (i j a c : Fin n) :
    (minorTwo K o i j a c).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _))

theorem detDegree (I J : Fin 3 → Fin n) : (det3 K false I J).IsHomogeneous 3 :=
  (((minorDegree _ _ _ _ _).mul (isHomogeneous_X K _)).sub
    ((minorDegree _ _ _ _ _).mul (isHomogeneous_X K _))).add
    ((minorDegree _ _ _ _ _).mul (isHomogeneous_X K _))

variable [CharZero K]

theorem W1_all (a b : Cell n) (axis : a.1 = b.1 ∨ a.2 = b.2) (f : Op K n 1)
    (xf : phi P 1 (by omega) f = 0) :
    vanishes P n2 3 f (X a ^ 2 * X b) :=
  allGrades P n2 _ _ _ (((isHomogeneous_X K a).pow 2).mul (isHomogeneous_X K b))
    (W1 (d := 1) P n2 a b axis f xf)

theorem W2_all (I J : Fin 3 → Fin n) (g : Cell n) (f : Op K n 1)
    (xf : phi P 1 (by omega) f = 0) :
    vanishes P n2 4 f (det3 K false I J * X g) :=
  allGrades P n2 _ _ _ ((detDegree I J).mul (isHomogeneous_X K g))
    (fun h ↦ W2 P n2 h I J g f xf)

theorem W3_all (o : Bool) (i j a c b : Fin n) (f : Op K n 1)
    (xf : phi P 1 (by omega) f = 0) :
    vanishes P n2 5 f ((minorTwo K o i j a c)^2 * X (orient o i b)) :=
  allGrades P n2 _ _ _ (((minorDegree o i j a c).pow 2).mul (isHomogeneous_X K _))
    (fun h ↦ W3 (d := 3) P n2 h o i j a c b f xf)

end PermExit1.F3
