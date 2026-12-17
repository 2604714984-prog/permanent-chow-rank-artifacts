module

public import PermExit1.F3Axis


set_option maxHeartbeats 550000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct MvPolynomial

variable {K : Type*} [Field K] {n d : ℕ}

variable (P : Parent K n) (n2 : 2 ≤ n) (h : d+2 ≤ n)

theorem skewChain (a t b : Cell n) (r : Poly K n) :
    skew P n2 h a t (X b * r) =
    skew P n2 h b t (X a * r) + skew P n2 h a b (X t * r) := by
  simp only [skew_apply]
  rw [mul_left_comm (X b) (X a), mul_left_comm (X t) (X a), mul_left_comm (X b) (X t)]
  abel

def minorTwo (K : Type*) [Field K] (o : Bool) (i j a c : Fin n) : Poly K n :=
  X (orient o i a) * X (orient o j c) - X (orient o i c) * X (orient o j a)

variable [CharZero K] (h5 : 5 ≤ n) (o : Bool)
local notation "D[" i "," b ";" z "," l "]" => skew P n2 (d := 3) h5 (orient o i b) (orient o z l)
local notation "x[" i "," a "]" => (X (orient o i a) : Poly K n)

theorem rectExpand (i b z l j a c : Fin n) (u : Op K n 2) :
    D[i,b;z,l] (minorTwo K o i j a c * u.val) =
    D[j,c;z,l] (x[i,a] * (x[i,b] * u.val)) -
    D[j,a;z,l] (x[i,c] * (x[i,b] * u.val)) := by
  have he := parallelSkew P n2 (d := 3) h5 o i b j a c (mulOp (cellOp K (orient o z l)) u)
  change D[i,b;j,c] (x[i,a] * (x[z,l] * u.val)) = D[i,b;j,a] (x[i,c] * (x[z,l] * u.val)) at he
  rw [minorTwo,sub_mul,map_sub,mul_comm x[i,a] x[j,c],mul_comm x[i,c] x[j,a],
    mul_assoc,mul_assoc,skewChain,skewChain P n2 _ _ _ (orient o j a),
    mul_left_comm x[i,b] x[i,a],mul_left_comm x[i,b] x[i,c],
    mul_left_comm x[z,l] x[i,a],mul_left_comm x[z,l] x[i,c],he]
  abel

theorem rectParallel (i b z l j a c r s : Fin n) :
    D[i,b;z,l] (minorTwo K o i j a c * (x[j,r] * x[i,s])) =
    D[i,b;z,r] (minorTwo K o i j a c * (x[j,l] * x[i,s])) := by
  have hl := rectExpand P n2 h5 o i b z l j a c (cellPair K (orient o j r) (orient o i s))
  have hr := rectExpand P n2 h5 o i b z r j a c (cellPair K (orient o j l) (orient o i s))
  simp only [cellPair] at hl hr
  rw [hl,hr]
  have e (v k : Fin n) :
      D[j,k;z,l] (x[i,v] * (x[i,b] * (x[j,r] * x[i,s]))) =
      D[j,k;z,r] (x[i,v] * (x[i,b] * (x[j,l] * x[i,s]))) := by
    rw [mul_left_comm x[i,b] x[j,r],mul_left_comm x[i,v] x[j,r],
      mul_left_comm x[i,b] x[j,l],mul_left_comm x[i,v] x[j,l]]
    exact parallelSkew P n2 h5 o j k z r l
      (mulOp (cellOp K (orient o i v)) (cellPair K (orient o i b) (orient o i s)))
  rw [e,e]

theorem rectSkew (i b z l j a c : Fin n) :
    D[i,b;z,l] ((minorTwo K o i j a c)^2) = 0 := by
  let Δ := minorTwo K o i j a c
  have e (v r : Fin n) :
      D[i,b;z,l] (Δ * (x[i,v] * x[j,r])) =
      D[i,b;z,v] (Δ * (x[j,r] * x[i,l])) := by
    rw [mul_left_comm Δ, mul_comm x[j,r] x[i,l],mul_left_comm Δ]
    exact parallelSkew P n2 h5 o i b z v l
      (mulOp (rectQuad K n2 o i j a c).val (cellOp K (orient o j r)))
  change D[i,b;z,l] (Δ ^ 2) = 0
  rw [sq,show Δ * Δ = Δ * (x[i,a] * x[j,c]) - Δ * (x[i,c] * x[j,a]) from mul_sub _ _ _,
    map_sub,e,e]
  exact sub_eq_zero.mpr (rectParallel P n2 h5 o i b z a j a c c l)

theorem W3 (i j a c b : Fin n) (f : Op K n 1) (xf : phi P 1 (by omega) f = 0) :
    word P n2 5 h5 f ((minorTwo K o i j a c)^2 * x[i,b]) = 0 := by
  rw [mul_comm]
  apply combineSkew P n2 (d := 3) h5 _ _ xf
  rintro ⟨z,l⟩
  cases o
  · exact rectSkew P n2 h5 false i b z l j a c
  · exact rectSkew P n2 h5 true i b l z j a c

end PermExit1.F3
