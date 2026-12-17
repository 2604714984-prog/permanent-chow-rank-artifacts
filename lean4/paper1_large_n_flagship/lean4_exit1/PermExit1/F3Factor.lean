module

public import PermExit1.F3Div
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset MvPolynomial

variable {K : Type*} [Field K] {m s q : ℕ}

theorem differentMinor (A B : Sub (Fin m) q) (ne : A ≠ B) :
    ¬minor K A ∣ minor K B := by
  have hs : ¬ A.val ⊆ B.val := fun h ↦ ne (Subtype.ext
    (eq_of_subset_of_card_le h (by rw [A.property,B.property])))
  obtain ⟨t,ht,hb⟩ := not_subset.mp hs
  obtain ⟨i,hi⟩ := (rowEnum A).surjective ⟨t,ht⟩
  let x := fun a : Fin m × Fin q ↦ if h : a.1 ∈ B.val then
    (1 : Matrix (Fin q) (Fin q) K) ((rowEnum B).symm ⟨a.1,h⟩) a.2 else 0
  have he : (MvPolynomial.eval x).mapMatrix (genericRows K B) = 1 := by
    ext k j
    simp [genericRows,RingHom.mapMatrix_apply,x]
    change (1 : Matrix (Fin q) (Fin q) K) ((rowEnum B).symm (rowEnum B k)) j = _
    rw [Equiv.symm_apply_apply]
  have ha : MvPolynomial.eval x (minor K A) = 0 := by
    rw [minor,RingHom.map_det]
    apply det_eq_zero_of_row_eq_zero i
    intro j
    simp [genericRows,RingHom.mapMatrix_apply,x,hi,hb]
  rintro ⟨f,hf⟩
  have h : MvPolynomial.eval x (minor K B) = 1 := by rw [minor,RingHom.map_det,he,det_one]
  rw [hf,map_mul,ha,zero_mul] at h
  exact zero_ne_one h

theorem productPower [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q)
    (S : Finset (Sub (Fin m) q)) :
    (∏ A ∈ S, minor K A ^ catalan s) ∣ (squareAdj hq hm (genericMatrix K m q)).det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert A S ha ih =>
    obtain ⟨f,hf⟩ := ih
    have hp := (adj_mod_kernel K A hq.1 hm).1
    have hn : ¬ minor K A ∣ ∏ B ∈ S, minor K B ^ catalan s := by
      intro h
      obtain ⟨B,hB,hg⟩ := (hp.dvd_finsetProd_iff _).mp h
      exact differentMinor A B (by rintro rfl;contradiction) (hp.dvd_of_dvd_pow hg)
    have he := minorPower (K := K) A hq hm
    rw [hf] at he
    rw [prod_insert ha,hf,mul_comm (minor K A ^ catalan s)]
    exact mul_dvd_mul_left _ (hp.pow_dvd_of_dvd_mul_left _ hn he)

theorem homDet {I J : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I (MvPolynomial J K))
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous (Fintype.card I) := by
  rw [det_apply']
  apply IsHomogeneous.sum
  intro σ _
  have hu : ((↑(Equiv.Perm.sign σ) : ℤ) : MvPolynomial J K) =
      C ((↑(Equiv.Perm.sign σ) : ℤ) : K) := (map_intCast _ _).symm
  rw [hu]
  have ht := IsHomogeneous.prod univ (fun i ↦ M (σ i) i) (fun _ ↦ 1) (fun i _ ↦ h _ _)
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one,zero_add] using
    (isHomogeneous_C J ((↑(Equiv.Perm.sign σ) : ℤ) : K)).mul ht

theorem homMinor (A : Sub (Fin m) q) : (minor K A).IsHomogeneous q := by
  simpa only [minor,Fintype.card_fin] using homDet (genericRows K A) (fun i j ↦ isHomogeneous_X K _)

theorem homAdj (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    (squareAdj hq hm (genericMatrix K m q)).det.IsHomogeneous (q * m.choose q * catalan s) := by
  rw [← (adjSize m s q hq hm).2,← (adjSize m s q hq hm).1]
  apply homDet
  intro i j
  simp only [squareAdj,Adj,submatrix_apply,of_apply,genericMatrix]
  apply IsHomogeneous.sum
  intro t _
  apply IsHomogeneous.sum
  intro a _
  have e (P : Prop) [Decidable P] (c : ℕ) :
      (if P then (c : Coeff K m q) * X (t,a) else 0).IsHomogeneous 1 := by
    split
    · rw [show (c : Coeff K m q) = C (c:K) from (map_natCast _ _).symm]
      exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
    · exact isHomogeneous_zero _ _ _
  exact e _ _


theorem universalAdj [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    (squareAdj hq hm (genericMatrix K m q)).det ≠ 0 := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hex : ∃ x, MvPolynomial.eval x (∏ A : Sub (Fin m) q, minor K A) ≠ 0 := by
    by_contra! h
    exact (prod_ne_zero_iff.mpr (fun A _ ↦ (primeMinor A hq.1).ne_zero) :
      (∏ A : Sub (Fin m) q, minor K A) ≠ 0) (MvPolynomial.funext (by simp [h]))
  obtain ⟨x,hx⟩ := hex
  rw [map_prod] at hx
  have hg (A : Sub (Fin m) q) :
      (subsetRows A ((genericMatrix K m q).map (MvPolynomial.eval x))).det ≠ 0 := by
    have he := prod_ne_zero_iff.mp hx A (mem_univ _)
    rw [minor,RingHom.map_det] at he
    exact he
  intro h
  apply adj_generic hq hm _ hg
  rw [← mapAdj,← RingHom.map_det,h,map_zero]

theorem adj_factor (K : Type*) [Field K] [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    ∃ u : Kˣ, (squareAdj hq hm (genericMatrix K m q)).det =
      C (u : K) * ∏ A : Sub (Fin m) q, minor K A ^ catalan s := by
  obtain ⟨g,hg⟩ := productPower (K := K) hq hm univ
  have hn := universalAdj (K := K) hq hm
  have hd := (homAdj (K := K) hq hm).totalDegree hn
  rw [hg] at hn hd
  have ht : (∏ A : Sub (Fin m) q, minor K A ^ catalan s).IsHomogeneous
      (q * m.choose q * catalan s) := by
    have h := IsHomogeneous.prod univ (fun A : Sub (Fin m) q ↦ minor K A ^ catalan s)
      (fun _ ↦ q * catalan s) (fun A _ ↦ (homMinor A).pow _)
    have e : Fintype.card (Sub (Fin m) q) = m.choose q := by simp [Sub]
    rw [sum_const,card_univ,e,smul_eq_mul,mul_left_comm,← mul_assoc] at h
    exact h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    ht.totalDegree (left_ne_zero_of_mul hn)] at hd
  have eq := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree = 0 by omega)
  have hc : g.coeff 0 ≠ 0 := fun he ↦ right_ne_zero_of_mul hn (eq.trans (by rw [he,map_zero]))
  refine ⟨Units.mk0 _ hc,?_⟩
  rw [hg,mul_comm]
  exact congrArg (· * _) eq

end PermExit1.F3
