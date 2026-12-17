module
public import PermExit4.Minor

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

abbrev PairVec (K : Type*) (n : ℕ) := (Fin n → K) × (Fin n → K)
abbrev Square (K : Type*) (n : ℕ) := Fin n → Fin n → K

def outer (p : PairVec K n) : Square K n := fun i j => p.1 i * p.2 j

def pairRing (K : Type*) [Field K] (n : ℕ) :=
  productRing (powerRing (line K) (Fin n)) (powerRing (line K) (Fin n))

theorem pair_domain [CharZero K] : NoZeroDivisors (pairRing K n) := by
  have := line_domain (K := K)
  have := power_domain (line K) (Fin n)
  exact product_domain _ _

theorem coord_outer (i j : Fin n) : (fun p => outer p i j) ∈ pairRing K n := by
  let R := powerRing (line K) (Fin n)
  exact ⟨fun y => R.mul_mem (power_coord line_coord i) (R.algebraMap_mem (y j)),
    fun x => R.mul_mem (R.algebraMap_mem (x i)) (power_coord line_coord j)⟩

theorem outer_sum (z : Square K n) :
    ∑ i, outer (Pi.single i (1 : K),z i) = z := by
  funext i j
  simp [outer,Pi.single_apply,ite_mul]

theorem outer_regular : Regular (pairRing K n) outer := by
  let E := fun (i j : Fin n) => outer (Pi.single i (1 : K), Pi.single j (1 : K))
  have eq : (outer : PairVec K n → Square K n) =
      fun p => ∑ i, ∑ j, outer p i j • E i j := by
    funext p i j
    simp [E,outer,Pi.single_apply,mul_ite]
  rw [eq]
  exact regular_sum _ (f := fun i p => ∑ j, outer p i j • E i j) fun i _ =>
    regular_sum _ (f := fun j p => outer p i j • E i j) fun j _ =>
      Regular.smul (coord_outer i j) (regular_const _)

theorem outer_full [CharZero K] (z : Square K n) : z ∈ affineSpan K (Set.range outer) := by
  have h : ((1 : K),z) ∈ hull K outer := by
    have h0 : ((1 : K),(0 : Square K n)) ∈ hull K outer :=
      Submodule.subset_span ⟨0,by ext <;> simp [outer,liftPoint]⟩
    have hz (p : PairVec K n) : ((0 : K),outer p) ∈ hull K outer := by
      have hp : liftPoint K outer p ∈ hull K outer := Submodule.subset_span ⟨p,rfl⟩
      simpa [liftPoint] using (hull K (outer (n := n) (K := K))).sub_mem hp h0
    have he := (hull K (outer (n := n) (K := K))).add_mem h0 ((hull K (outer (n := n) (K := K))).sum_mem
      (t := univ) (fun i _ => hz (Pi.single i (1 : K),z i)))
    have eq : ((1 : K),(0 : Square K n)) + ∑ i, ((0 : K),outer (Pi.single i 1,z i)) = (1,z) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum,outer_sum])
    rwa [eq] at he
  simpa using (affine_iff (m := 1) (K := K) (φ := outer) (P := z) (by decide)).mpr (by simpa)

def eye (K : Type*) [Field K] (n : ℕ) : Square K n := fun i j => if i = j then 1 else 0

def rest (S : Finset (Fin m)) (p : Fin m → PairVec K n) :=
  eye K n - ∑ i ∈ S, outer (p i)

theorem reg_matrix_det {X : Type*} {R : Subalgebra K (X → K)}
    {M : X → Square K n} (h : ∀ i j, (fun x => M x i j) ∈ R) :
    (fun x => (Matrix.of (M x)).det) ∈ R := by
  let A : Matrix (Fin n) (Fin n) R := Matrix.of fun i j => ⟨_,h i j⟩
  have eq : (fun x => (Matrix.of (M x)).det) = (A.det : X → K) := by
    funext x
    let e := (Pi.evalRingHom (fun _ : X => K) x).comp R.val.toRingHom
    change _ = e A.det
    rw [RingHom.map_det]; rfl
  rw [eq]
  exact A.det.property

theorem rest_patch (S : Finset (Fin m)) :
    Patch (pairRing K n) {p | (Matrix.of (rest S p)).det ≠ 0} := by
  refine ⟨_,reg_matrix_det (M := rest S) ?_,⟨0,?_⟩,fun _ => id⟩
  · intro i j
    let R := powerRing (pairRing K n) (Fin m)
    have h := R.sum_mem (t := S) (f := fun k p => outer (p k) i j)
      fun k _ => power_coord (coord_outer i j) k
    convert R.sub_mem (R.algebraMap_mem (eye K n i j)) h using 1
    funext p; simp [rest]
  · have e : Matrix.of (rest S (0 : Fin m → PairVec K n)) = 1 := by
      ext; simp [rest,outer,eye,Matrix.one_apply]
    rw [e,Matrix.det_one]; exact one_ne_zero

theorem degree_det (a : Square K n) :
    (fun z : Square K n => (Matrix.of (a+z)).det) ∈ polynomials K (Square K n) n := by
  simp_rw [Matrix.det_apply']
  let L := fun i j : Fin n => (LinearMap.proj j : (Fin n → K) →ₗ[K] K).comp
    (LinearMap.proj i : Square K n →ₗ[K] (Fin n → K))
  have h (p : Equiv.Perm (Fin n)) := degree_product univ (fun i => L (p i) i) a
  simp only [card_univ,Fintype.card_fin] at h
  have hh := (polynomials K (Square K n) n).sum_mem (t := univ)
    (fun p _ => Submodule.smul_mem _ ((Equiv.Perm.sign p : ℤ) : K) (h p))
  convert hh using 1
  funext r
  rw [Finset.sum_apply]; rfl

/-- Sharpness for any reading set, using an affine rank-one parametrization. -/
theorem sharp_budget (S : Finset (Fin m)) (hn : n = m-S.card+1) :
    ∃ Q : (Fin m → PairVec K n) → Square K n → K, Reads S Q ∧
      ∀ p, (Matrix.of (rest S p)).det ≠ 0 →
        Q p ∈ polynomials K _ n ∧ Q p 0 = 0 ∧ Q p (residual outer (eye K n) p) = 1 ∧
        ∀ t : K, Q p (t • rest S p) = 1 - (1+t)^n := by
  let d := fun a : Square K n => (Matrix.of a).det
  refine ⟨fun p r => 1 - (d (rest S p))⁻¹ * d (rest S p+r),?_,?_⟩
  · intro p q he
    have e : rest S p = rest S q := by
      unfold rest
      rw [sum_congr (s₂ := S) rfl fun i hi => congrArg outer (he i hi)]
    simp only [e]
  intro p hp
  have hd : d (rest S p) ≠ 0 := hp
  refine ⟨Submodule.sub_mem _ (poly_const _ 1) (Submodule.smul_mem _ _ (degree_det _)),
    by simp [hd],?_,?_⟩
  · let T := univ \ S
    let A : Matrix (Fin n) T K := Matrix.of fun i k => (p k).1 i
    let B : Matrix T (Fin n) K := Matrix.of fun k j => (p k).2 j
    have eq : Matrix.of (rest S p + residual outer (eye K n) p) = A * B := by
      have e : rest S p + residual outer (eye K n) p = ∑ i ∈ T, outer (p i) := by
        unfold rest residual
        rw [← sum_sdiff (subset_univ S)]
        unfold T; abel
      rw [e]
      ext i j
      simp [A,B,Matrix.mul_apply,outer]
      exact (sum_attach T (fun k => (p k).1 i * (p k).2 j)).symm
    have hz : (A*B).det = 0 := by
      by_contra h
      have hr := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
      rw [Matrix.rank_of_det_ne_zero h,Fintype.card_fin,Fintype.card_coe,
        card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fin] at hr
      omega
    simp only [d,eq,hz,mul_zero,sub_zero]
  · intro t
    have he : Matrix.of (rest S p + t • rest S p) = (1+t) • Matrix.of (rest S p) := by
      rw [add_smul,one_smul]; rfl
    simp only [d,he,Matrix.det_smul,Fintype.card_fin]
    rw [mul_left_comm,inv_mul_cancel₀ hp,mul_one]

end PermExit4

