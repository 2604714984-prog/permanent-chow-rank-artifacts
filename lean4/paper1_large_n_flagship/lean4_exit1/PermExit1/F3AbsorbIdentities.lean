module

public import PermExit1.F3Absorption

set_option maxHeartbeats 750000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} (n2 : 2 ≤ n)

theorem minorMem (o : Bool) (i j b c : Fin n) :
    minorTwo K o i j b c ∈ quadForms K n n2 :=
  ⟨_,(rectQuad K n2 o i j b c).property,rfl⟩

theorem rowMem (o : Bool) (i a b : Fin n) :
    X (orient o i a) * X (orient o i b) ∈ quadForms K n n2 :=
  ⟨_,(axisQuad K n2 (orient o i a) (orient o i b) (by cases o <;> simp [orient])).property,rfl⟩

local notation "D[" i "," j ";" a "," b "]" => minorTwo K false i j a b

theorem detAbsorbs (I J : Fin 3 → Fin n) (g : Cell n) :
    det3 K false I J * X g ∈ (quadForms K n n2)^2 := by
  let i := I 0
  let j := I 1
  let k := I 2
  let a := J 0
  let b := J 1
  let c := J 2
  let z := g.1
  let t := g.2
  let M := quadForms K n n2
  have both (x y u v r s h l : Fin n) : D[x,y;u,v] * D[r,s;h,l] ∈ M^2 := by
    rw [pow_two]
    exact Submodule.mul_mem_mul (minorMem n2 ..) (minorMem n2 ..)
  apply (Submodule.smul_mem_iff _ (show (2:K) ≠ 0 by norm_num)).mp
  rw [show (2:K) • (det3 K false I J * X g) =
    (D[j,k;b,c] * D[i,z;a,t] - D[j,k;a,c] * D[i,z;b,t] + D[j,k;a,b] * D[i,z;c,t]) -
    (D[i,k;b,c] * D[j,z;a,t] - D[i,k;a,c] * D[j,z;b,t] + D[i,k;a,b] * D[j,z;c,t]) -
    (D[i,j;a,t] * D[k,z;b,c] - D[i,j;b,t] * D[k,z;a,c] + D[i,j;c,t] * D[k,z;a,b]) from by
      rw [two_smul K]
      simp only [det3,minorTwo,orient,Bool.false_eq_true,ite_false,i,j,k,a,b,c,z,t]
      ring]
  repeat' first | apply Submodule.add_mem | apply Submodule.sub_mem
  all_goals apply both

def fifthForm (K : Type*) [Field K] (o : Bool) (i j a b c d e : Fin n) : Poly K n :=
  X (orient o i a) * minorTwo K o i j d e * minorTwo K o i j b c

omit [CharZero K] in
theorem fifthDegree (o : Bool) (i j a b c d e : Fin n) :
    (fifthForm K o i j a b c d e).IsHomogeneous 5 :=
  ((isHomogeneous_X K _).mul (minorDegree o i j d e)).mul (minorDegree o i j b c)

theorem fifthAbsorbs (o : Bool) (i j a b c d e k l : Fin n) :
    fifthForm K o i j a b c d e * X (orient o k l) ∈ (quadForms K n n2)^3 := by
  let M := quadForms K n n2
  let x (v w : Fin n) : Poly K n := X (orient o v w)
  let delta := minorTwo K o i j d e
  have h (v) : x i a * x j v * delta ∈ M^2 := by
    rw [pow_two,show x i a * x j v * delta =
      (x i a*x i d)*(x j v*x j e) - (x i a*x i e)*(x j v*x j d) from by
        simp only [x,delta,minorTwo];ring]
    exact Submodule.sub_mem _
      (Submodule.mul_mem_mul (rowMem n2 ..) (rowMem n2 ..))
      (Submodule.mul_mem_mul (rowMem n2 ..) (rowMem n2 ..))
  have g : x i a * x i l * delta ∈ M^2 := by
    rw [pow_two]
    exact Submodule.mul_mem_mul (rowMem n2 ..) (minorMem n2 ..)
  rw [show fifthForm K o i j a b c d e * X (orient o k l) =
      (x i a * x i l * delta) * minorTwo K o k j b c +
      ((x i a * x j c * delta) * minorTwo K o i k b l -
      (x i a * x j b * delta) * minorTwo K o i k c l) from by
        simp only [fifthForm,delta,minorTwo,x];ring, pow_succ]
  exact Submodule.add_mem _ (Submodule.mul_mem_mul g (minorMem n2 ..))
    (Submodule.sub_mem _ (Submodule.mul_mem_mul (h c) (minorMem n2 ..))
      (Submodule.mul_mem_mul (h b) (minorMem n2 ..)))

theorem detInSpace (L : Parent K n) (hn : 3 ≤ n) (o : Bool) (I J : Fin 3 → Fin n) :
    ∃ z : Op K n 3, z.val = det3 K o I J ∧ phi L 3 hn z ∈ absorbers L n2 3 := by
  have h (A B : Fin 3 → Fin n) :
      ∃ z : Op K n 3, z.val = det3 K false A B ∧ phi L 3 hn z ∈ absorbers L n2 3 :=
    ⟨⟨_,detDegree A B⟩,rfl,absorbsCells L n2 hn _ (detAbsorbs n2 A B)⟩
  cases o
  · exact h I J
  · rw [detTranspose];exact h J I

theorem fifthInSpace (L : Parent K n) (hn : 5 ≤ n) (o : Bool) (i j a b c d e : Fin n) :
    phi L 5 hn ⟨_,fifthDegree o i j a b c d e⟩ ∈ absorbers L n2 5 := by
  apply absorbsCells
  rintro ⟨k,l⟩
  cases o
  · exact fifthAbsorbs n2 false i j a b c d e k l
  · exact fifthAbsorbs n2 true i j a b c d e l k

end PermExit1.F3
