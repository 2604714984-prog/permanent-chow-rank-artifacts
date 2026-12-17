module

public import PermExit1.F3Singular
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset MvPolynomial

variable {K : Type*} [Field K] {m q : ℕ} {I : Type*}

def stretch (S : I → Prop) [DecidablePred S] :
    MvPolynomial I K →+* Polynomial (MvPolynomial I K) :=
  eval₂Hom (Polynomial.C.comp C) fun i ↦
    if S i then Polynomial.X * Polynomial.C (X i) else Polynomial.C (X i)

def ignores (S : I → Prop) (p : MvPolynomial I K) :=
  ∀ x y : I → K, (∀ i, ¬ S i → x i = y i) → MvPolynomial.eval x p = MvPolynomial.eval y p

theorem eraseAxis (S : I → Prop) [DecidablePred S] (p : MvPolynomial I K)
    (h : (stretch S p).natDegree = 0) : ignores S p := by
  have h1 : (Polynomial.evalRingHom 1).comp
      (stretch S : MvPolynomial I K →+* _) = RingHom.id _ := by
    ext <;> simp [stretch,eval₂Hom_X',apply_ite]
  have e : Polynomial.eval 0 (stretch S p) = p := by
    have he : Polynomial.eval 1 (stretch S p) = p := DFunLike.congr_fun h1 p
    refine Eq.trans ?_ he
    exact (show Polynomial.eval 0 (stretch S p) = Polynomial.eval 1 (stretch S p) by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h];simp)
  intro x y hxy
  have he : (MvPolynomial.eval x).comp ((Polynomial.evalRingHom 0).comp (stretch S)) =
      (MvPolynomial.eval y).comp ((Polynomial.evalRingHom 0).comp (stretch S)) := by
    ext i
    · simp [stretch]
    · by_cases hi : S i <;> simp [stretch,eval₂Hom_X',hi,hxy]
  conv_lhs => rw [← e]
  conv_rhs => rw [← e]
  exact DFunLike.congr_fun he p

theorem splitAxis (S : I → Prop) [DecidablePred S] (f g : MvPolynomial I K)
    (hne : f*g ≠ 0) (he : stretch S (f*g) = Polynomial.X * Polynomial.C (f*g)) :
    ignores S f ∨ ignores S g := by
  have hn := Polynomial.C_ne_zero.mpr hne
  have h : stretch S (f*g) ≠ 0 := he.symm ▸ mul_ne_zero Polynomial.X_ne_zero hn
  rw [map_mul] at h
  have hd := congrArg Polynomial.natDegree he
  rw [map_mul,Polynomial.natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
    Polynomial.natDegree_mul Polynomial.X_ne_zero hn,Polynomial.natDegree_X,Polynomial.natDegree_C] at hd
  by_cases hf : (stretch S f).natDegree = 0
  · exact .inl (eraseAxis _ _ hf)
  · exact .inr (eraseAxis _ _ (by omega))


abbrev Coeff (K : Type*) [Field K] (m q : ℕ) := MvPolynomial (Fin m × Fin q) K

def genericRows (K : Type*) [Field K] (A : Sub (Fin m) q) :
    Matrix (Fin q) (Fin q) (Coeff K m q) :=
  Matrix.of fun i j ↦ X ((rowEnum A i).val,j)

def minor (K : Type*) [Field K] (A : Sub (Fin m) q) := (genericRows K A).det

def rowAxis (A : Sub (Fin m) q) (i : Fin q) (x : Fin m × Fin q) := x.1 = (rowEnum A i).val
def colAxis (m : ℕ) (j : Fin q) (x : Fin m × Fin q) := x.2 = j

theorem stretchRow (A : Sub (Fin m) q) (i : Fin q) (K : Type*) [Field K] [DecidablePred (rowAxis A i)] :
    stretch (rowAxis A i) (minor K A) = Polynomial.X * Polynomial.C (minor K A) := by
  let v : Fin q → Polynomial (Coeff K m q) := fun t ↦ if t = i then Polynomial.X else 1
  have hc : (∏ t, v t) = Polynomial.X := by simp [v]
  unfold minor
  rw [RingHom.map_det,RingHom.map_det,← hc,← Matrix.det_mul_column]
  congr 1
  ext a j : 1
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,stretch,genericRows,of_apply,eval₂Hom_X']
  have hs : rowAxis A i ((rowEnum A a).val,j) ↔ a = i :=
    ⟨fun h ↦ (rowEnum A).injective (Subtype.ext h),by rintro rfl; rfl⟩
  simp only [hs]
  by_cases h : a = i <;> simp [h,v]

theorem stretchCol (A : Sub (Fin m) q) (i : Fin q) (K : Type*) [Field K] [DecidablePred (colAxis m i)] :
    stretch (colAxis m i) (minor K A) = Polynomial.X * Polynomial.C (minor K A) := by
  let v : Fin q → Polynomial (Coeff K m q) := fun t ↦ if t = i then Polynomial.X else 1
  have hc : (∏ t, v t) = Polynomial.X := by simp [v]
  unfold minor
  rw [RingHom.map_det,RingHom.map_det,← hc,← Matrix.det_mul_row]
  congr 1
  ext a j : 1
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,stretch,genericRows,of_apply,eval₂Hom_X']
  by_cases h : j = i <;> simp [colAxis,h,v]


theorem permEval (A : Sub (Fin m) q) (i j : Fin q) (K : Type*) [Field K] :
    ∃ x y : Fin m × Fin q → K,
      MvPolynomial.eval x (minor K A) ≠ 0 ∧ MvPolynomial.eval y (minor K A) = 0 ∧
      (∀ a, ¬ rowAxis A i a → x a = y a) ∧ (∀ a, ¬ colAxis m j a → x a = y a) := by
  let r := fun k ↦ (rowEnum A k).val
  have hr : Function.Injective r := Subtype.val_injective.comp (rowEnum A).injective
  let P := (1 : Matrix (Fin q) (Fin q) K).submatrix (Equiv.swap i j) _root_.id
  let x := fun a : Fin m × Fin q ↦ Function.extend r (fun k ↦ P k a.2) 0 a.1
  have hx (k b : Fin q) : x (r k,b) = P k b := hr.extend_apply (fun t ↦ P t b) 0 k
  let y := fun a : Fin m × Fin q ↦ if a.1 = r i then (0:K) else x a
  refine ⟨x,y,?_,?_,?_,?_⟩
  · have h : (MvPolynomial.eval x).mapMatrix (genericRows K A) = P := by
      ext k b
      simpa [genericRows,RingHom.mapMatrix_apply] using hx k b
    rw [minor,RingHom.map_det,h]
    by_cases he : i = j <;> simp [P,det_permute,he]
  · rw [minor,RingHom.map_det]
    apply det_eq_zero_of_row_eq_zero i
    intro a
    simp [genericRows,RingHom.mapMatrix_apply,y,r]
  · intro a ha
    exact (ite_eq_right ha).symm
  · rintro ⟨a,b⟩ h
    change b ≠ j at h
    by_cases hh : a = r i
    · subst a
      simp [y,hx,P,Ne.symm h]
    · simp [y,hh]

theorem constantByCols [Infinite K] (f : Coeff K m q) (hn : f ≠ 0)
    (h : ∀ j : Fin q, ignores (colAxis m j) f) : IsUnit f := by
  have aux (S : Finset (Fin q)) (x : Fin m × Fin q → K) :
      MvPolynomial.eval x f = MvPolynomial.eval (fun a ↦ if a.2 ∈ S then 0 else x a) f := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S _ ih =>
      refine ih.trans (h j _ _ ?_)
      rintro ⟨a,b⟩ hb
      change b ≠ j at hb
      simp [hb]
  have hf : f = C (MvPolynomial.eval 0 f) :=
    MvPolynomial.funext (fun x ↦ by simpa using aux univ x)
  have hh : MvPolynomial.eval 0 f ≠ 0 := by
    intro hz
    rw [hz,map_zero] at hf
    exact hn hf
  exact hf.symm ▸ (isUnit_iff_ne_zero.mpr hh).map C

theorem primeMinor [Infinite K] (A : Sub (Fin m) q) (hq : 0 < q) : Prime (minor K A) := by
  classical
  let i : Fin q := ⟨0,hq⟩
  apply Irreducible.prime
  obtain ⟨x,y,hx,hy,_,_⟩ := permEval A i i K
  have hn : minor K A ≠ 0 := fun h ↦ hx (by rw [h,map_zero])
  refine ⟨fun h ↦ (h.map (MvPolynomial.eval y)).ne_zero hy,?_⟩
  intro f g h
  have hp : f*g ≠ 0 := h ▸ hn
  have hh (j : Fin q) : ignores (colAxis m j) f ∨ ignores (colAxis m j) g := by
    apply splitAxis _ _ _ hp
    rw [← h]
    exact stretchCol A j K
  have hv : ignores (rowAxis A i) f ∨ ignores (rowAxis A i) g := by
    apply splitAxis _ _ _ hp
    rw [← h]
    exact stretchRow A i K
  rcases hv with hf | hg
  · left
    apply constantByCols f (left_ne_zero_of_mul hp)
    intro j
    apply (hh j).resolve_right
    intro hg
    obtain ⟨a,b,ha,hb,hr,hc⟩ := permEval A i j K
    rw [h,map_mul,hf a b hr,hg a b hc,← map_mul,← h,hb] at ha
    exact ha rfl
  · right
    apply constantByCols g (right_ne_zero_of_mul hp)
    intro j
    apply (hh j).resolve_left
    intro hf
    obtain ⟨a,b,ha,hb,hr,hc⟩ := permEval A i j K
    rw [h,map_mul,hg a b hr,hf a b hc,← map_mul,← h,hb] at ha
    exact ha rfl


open Module

def genericMatrix (K : Type*) [Field K] (m q : ℕ) : Matrix (Fin m) (Fin q) (Coeff K m q) :=
  Matrix.of fun i j ↦ X (i,j)

abbrev minorIdeal (K : Type*) [Field K] (A : Sub (Fin m) q) :=
  Ideal.span ({minor K A} : Set (Coeff K m q))

theorem minorIdealPrime [Infinite K] (A : Sub (Fin m) q) (hq : 0 < q) :
    (minorIdeal K A).IsPrime :=
  (Ideal.span_singleton_prime (primeMinor A hq).ne_zero).mpr (primeMinor A hq)

def reduceMinor (K : Type*) [Field K] (A : Sub (Fin m) q) [(minorIdeal K A).IsPrime] :
    Coeff K m q →+* FractionRing (Coeff K m q ⧸ minorIdeal K A) :=
  (algebraMap _ _).comp (Ideal.Quotient.mk (minorIdeal K A))

theorem primeInZero [CharZero K] (A : Sub (Fin m) q) (hq : 0 < q) :
    (minorIdeal K A).IsPrime := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  exact minorIdealPrime A hq

theorem adj_mod_kernel (K : Type*) [Field K] [CharZero K] (A : Sub (Fin m) q)
    (hq : 0 < q) (hm : m = 2*s+q) :
    Prime (minor K A) ∧
    letI : (minorIdeal K A).IsPrime := primeInZero A hq
    catalan s ≤ finrank (FractionRing (Coeff K m q ⧸ minorIdeal K A))
      (LinearMap.ker (Adj s ((genericMatrix K m q).map (reduceMinor K A))).mulVecLin) := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let : (minorIdeal K A).IsPrime := primeInZero A hq
  refine ⟨primeMinor A hq,?_⟩
  let σ := reduceMinor K A
  let k := FractionRing (Coeff K m q ⧸ minorIdeal K A)
  let : CharZero k := ⟨by
    intro a b h
    apply Nat.cast_injective (R := K)
    apply (σ.comp (C : K →+* Coeff K m q)).injective
    rw [map_natCast,map_natCast]
    exact h⟩
  apply singularKernel hm _ A
  change (σ.mapMatrix (genericRows K A)).det = 0
  rw [← RingHom.map_det]
  have e : Ideal.Quotient.mk (minorIdeal K A) (minor K A) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  change algebraMap _ k (Ideal.Quotient.mk (minorIdeal K A) (minor K A)) = 0
  rw [e,map_zero]

end PermExit1.F3
