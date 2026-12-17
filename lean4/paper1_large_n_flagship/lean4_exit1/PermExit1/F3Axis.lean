module

public import PermExit1.F3Words


set_option maxHeartbeats 550000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n d : ℕ}

def orient (o : Bool) (i j : Fin n) : Cell n := if o then (j,i) else (i,j)

def axisQuad (K : Type*) [Field K] [CharZero K] (n2 : 2 ≤ n) (a b : Cell n)
    (h : a.1 = b.1 ∨ a.2 = b.2) : J_phys K n n2 :=
  ⟨cellPair K a b, (mem_Ann _ n2 _).mpr (axis_ann a b h)⟩

def rectQuad (K : Type*) [Field K] [CharZero K] (n2 : 2 ≤ n) (o : Bool) (i z r s : Fin n) :
    J_phys K n n2 :=
  ⟨cellPair K (orient o i r) (orient o z s) - cellPair K (orient o i s) (orient o z r),
    (mem_Ann _ n2 _).mpr (by
      cases o
      · exact rectangle_ann i z r s
      · have e := rectangle_ann (K := K) r s i z
        change act (X (r,i)*X (s,z)-X (s,i)*X (r,z)) _ = 0
        rw [mul_comm (X (s,i))]
        exact e)⟩

variable (P : Parent K n) (n2 : 2 ≤ n) (h : d+2 ≤ n)

theorem sameAxisSkew (a t b : Cell n) (ab : a.1 = b.1 ∨ a.2 = b.2)
    (tb : t.1 = b.1 ∨ t.2 = b.2) (u : Op K n d) :
    skew P n2 h a t (X b * u.val) = 0 := by
  have e := killRel P n2 h u
    (cellOp K t ⊗ₜ[K] axisQuad K n2 a b ab - cellOp K a ⊗ₜ[K] axisQuad K n2 t b tb)
    (by
      rw [map_sub]
      apply Subtype.ext
      change X t * (X a * X b) - X a * (X t * X b) = (0 : Poly K n)
      ring)
  rw [map_sub,map_sub,expandWord,expandWord] at e
  rw [skew_apply,← mul_assoc,← mul_assoc]
  exact e

theorem parallelSkew (o : Bool) (i b z r s : Fin n) (u : Op K n d) :
    skew P n2 h (orient o i b) (orient o z s) (X (orient o i r) * u.val) =
    skew P n2 h (orient o i b) (orient o z r) (X (orient o i s) * u.val) := by
  let A (a : Fin n) := axisQuad K n2 (orient o i a) (orient o i b) (by cases o <;> simp [orient])
  have e := killRel P n2 h u
    (cellOp K (orient o z s) ⊗ₜ[K] A r - cellOp K (orient o z r) ⊗ₜ[K] A s -
      cellOp K (orient o i b) ⊗ₜ[K] rectQuad K n2 o i z r s) (by
      rw [map_sub,map_sub]
      apply Subtype.ext
      simp only [cubic, TensorProduct.lift.tmul,LinearMap.compl₂_apply,Submodule.subtype_apply,
        Submodule.coe_sub, Submodule.coe_zero,mulOp_val,cellOp,A,axisQuad,cellPair,rectQuad]
      ring)
  rw [map_sub,map_sub,map_sub,map_sub,expandWord,expandWord,expandWord] at e
  simp only [A,axisQuad,cellPair,rectQuad,Submodule.coe_sub,sub_mul,map_sub,mul_assoc] at e
  rw [skew_apply,skew_apply, mul_left_comm (X (orient o i b)),mul_left_comm (X (orient o z s)),
    mul_left_comm (X (orient o i b)),mul_left_comm (X (orient o z r))]
  exact sub_eq_zero.mp (by
    rw [← e]
    abel)

theorem axisOriented (h3 : 3 ≤ n) (o : Bool) (i b z s k : Fin n) :
    skew P n2 (d := 1) h3 (orient o i b) (orient o z s)
      (X (orient o i b) * X (orient o k b)) = 0 := by
  rw [show X (orient o k b) = (cellOp K (orient o k b)).val from rfl, parallelSkew]
  change skew _ _ _ _ _ (X (orient o i s) * X (orient o k b)) = _
  rw [mul_comm]
  exact sameAxisSkew P n2 h3 _ _ _ (by cases o <;> simp [orient])
    (by cases o <;> simp [orient]) (cellOp K _)

theorem W1 (a b : Cell n) (axis : a.1 = b.1 ∨ a.2 = b.2)
    (f : Op K n 1) (xf : phi P 1 (by omega) f = 0) (h3 : 3 ≤ n) :
    word P n2 3 h3 f (X a ^ 2 * X b) = 0 := by
  rw [sq,mul_assoc]
  apply combineSkew P n2 (d := 1) h3 _ _ xf
  rintro ⟨z,s⟩
  obtain ⟨i,c⟩ := a
  obtain ⟨k,b⟩ := b
  change i = k ∨ c = b at axis
  rcases axis with rfl | rfl
  · exact axisOriented P n2 h3 true c i s z b
  · exact axisOriented P n2 h3 false i c z s k

end PermExit1.F3
