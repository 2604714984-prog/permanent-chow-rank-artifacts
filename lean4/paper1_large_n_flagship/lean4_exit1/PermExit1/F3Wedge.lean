module

public import PermExit1.F3Rect


set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct MvPolynomial

variable {K : Type*} [Field K] {n d : ℕ}

variable (P : Parent K n) (n2 : 2 ≤ n) (h4 : 4 ≤ n) (o : Bool)
local notation "x[" i "," a "]" => (X (orient o i a) : Poly K n)
local notation "D[" i "," b ";" z "," l "]" => skew P n2 (d := 2) h4 (orient o i b) (orient o z l)

def wedge (a b i j : Fin n) :=
  D[a,i;b,j] - D[a,j;b,i]

variable [CharZero K] (a b : Fin n)
local notation "E[" i "," j "]" => wedge P n2 h4 o a b i j

theorem wedgeRel (c i j k : Fin n) (u : Op K n 2) :
    E[j,k] (x[c,i] * u.val) - E[i,k] (x[c,j] * u.val) +
      E[i,j] (x[c,k] * u.val) = 0 := by
  let T (r s v w z : Fin n) := cellOp K (orient o r v) ⊗ₜ[K] rectQuad K n2 o c s w z
  have hz := killRel P n2 (d := 2) h4 u
    (T b a k i j + T a b k i j + T b a i j k + T a b i j k + T b a j k i + T a b j k i)
    (by
      simp only [map_add,T]
      apply Subtype.ext
      simp only [cubic,TensorProduct.lift.tmul,LinearMap.compl₂_apply,Submodule.subtype_apply,
        Submodule.coe_add,Submodule.coe_sub,Submodule.coe_zero,mulOp_val,cellOp,cellPair,rectQuad]
      ring)
  simp only [T,map_add,expandWord] at hz
  simp only [rectQuad,Submodule.coe_sub,cellPair,mul_sub,map_sub,mul_comm] at hz
  simp only [wedge,LinearMap.sub_apply,skew_apply,mul_left_comm,mul_comm]
  rw [← hz]
  abel

theorem wedgeMove (c i j k : Fin n) (u : Op K n 2) :
    E[j,k] (x[c,i] * u.val) = E[i,k] (x[c,j] * u.val) - E[i,j] (x[c,k] * u.val) := by
  have hz := wedgeRel P n2 h4 o a b c i j k u
  rw [← sub_eq_zero,← hz]
  abel

theorem wedgeShift (r s t i j p q k : Fin n) :
    E[i,j] (minorTwo K o r s p q * x[t,k]) =
    E[p,q] (minorTwo K o r s i j * x[t,k]) := by
  have u (l m : Fin n) :
      E[i,j] (x[r,l] * (x[s,m] * x[t,k])) =
      E[l,j] (x[r,i] * (x[s,m] * x[t,k])) - E[l,i] (x[r,j] * (x[s,m] * x[t,k])) :=
    wedgeMove P n2 h4 o a b r l i j (cellPair K _ _)
  have v (l m : Fin n) :
      E[p,l] (x[r,m] * (x[s,q] * x[t,k])) =
      E[q,l] (x[r,m] * (x[s,p] * x[t,k])) + E[p,q] (x[r,m] * (x[s,l] * x[t,k])) := by
    have e := wedgeRel P n2 h4 o a b s p q l (cellPair K (orient o r m) (orient o t k))
    simp only [cellPair] at e
    rw [mul_left_comm x[s,p] x[r,m],mul_left_comm x[s,q] x[r,m],
      mul_left_comm x[s,l] x[r,m]] at e
    rw [← sub_eq_zero, ← neg_eq_zero, ← e]
    abel
  simp only [minorTwo,sub_mul,map_sub,mul_assoc]
  rw [u,u,v,v]
  abel

def det3 (K : Type*) [Field K] (o : Bool) (I J : Fin 3 → Fin n) : Poly K n :=
  minorTwo K o (I 0) (I 1) (J 1) (J 2) * X (orient o (I 2) (J 0)) -
  minorTwo K o (I 0) (I 1) (J 0) (J 2) * X (orient o (I 2) (J 1)) +
  minorTwo K o (I 0) (I 1) (J 0) (J 1) * X (orient o (I 2) (J 2))

theorem wedgeDet (I J : Fin 3 → Fin n) (p q : Fin n) :
    E[p,q] (det3 K o I J) = 0 := by
  rw [det3,map_add,map_sub,← wedgeShift P n2 h4 o a b (I 0) (I 1) (I 2) _ _ p q (J 0),
    ← wedgeShift P n2 h4 o a b (I 0) (I 1) (I 2) _ _ p q (J 1),
    ← wedgeShift P n2 h4 o a b (I 0) (I 1) (I 2) _ _ p q (J 2),
    mul_comm (minorTwo ..),mul_comm (minorTwo ..) (X (orient o (I 2) (J 1))),
    mul_comm (minorTwo ..) (X (orient o (I 2) (J 2)))]
  exact wedgeRel P n2 h4 o a b (I 2) (J 0) (J 1) (J 2)
    (rectQuad K n2 o (I 0) (I 1) p q).val

omit [CharZero K] in
theorem detTranspose (I J : Fin 3 → Fin n) : det3 K true J I = det3 K false I J := by
  simp only [det3,minorTwo,orient,ite_true,Bool.false_eq_true,ite_false]
  ring

theorem W2 (I J : Fin 3 → Fin n) (g : Cell n) (f : Op K n 1)
    (xf : phi P 1 (by omega) f = 0) :
    word P n2 4 h4 f (det3 K false I J * X g) = 0 := by
  rw [mul_comm]
  apply combineSkew P n2 (d := 2) h4 _ _ xf
  obtain ⟨r,i⟩ := g
  rintro ⟨s,j⟩
  have hr := wedgeDet P n2 h4 false r s I J i j
  have hc := wedgeDet P n2 h4 true i j J I r s
  rw [detTranspose] at hc
  simp only [wedge,LinearMap.sub_apply,orient,ite_true,Bool.false_eq_true,ite_false] at hr hc
  have ha : skew P n2 (d := 2) h4 (s,i) (r,j) (det3 K false I J) =
      -skew P n2 (d := 2) h4 (r,j) (s,i) (det3 K false I J) := by
    rw [skew_apply,skew_apply,neg_sub]
  rw [ha, ← sub_eq_zero.mp hr,sub_neg_eq_add] at hc
  have hc' := (two_smul K _).trans hc
  exact (smul_eq_zero.mp hc').resolve_left (by norm_num)

end PermExit1.F3
