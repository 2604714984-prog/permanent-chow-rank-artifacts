module

public import PermExit1.F4Ranks

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_T.T
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [CharZero K] {j : ℕ}

def prolong (V : Op K n (j+1) →ₗ[K] Poly K n) : Op K n j →ₗ[K] Poly K n where
  toFun q := ∑ g, X g * V (mulOp q (cellOp K g))
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' c p := by simp [smul_sum]

omit [CharZero K] in
theorem prolong_d (V : Op K n (j+1) →ₗ[K] Poly K n)
    (hom : ∀ q, IsHomogeneous (V q) (n-(j+1)))
    (swap : ∀ (q : Op K n j) (g h : Cell n), pderiv h (V (mulOp q (cellOp K g))) =
      pderiv g (V (mulOp q (cellOp K h)))) (hj : j+1 ≤ n)
    (q : Op K n j) (h : Cell n) :
    pderiv h (prolong V q) = ((n-j : ℕ) : K) • V (mulOp q (cellOp K h)) := by
  change pderiv h (∑ g, X g * V (mulOp q (cellOp K g))) = _
  rw [map_sum]
  simp only [pderiv_mul,sum_add_distrib,swap q _ h]
  have he := euler (⟨_,hom (mulOp q (cellOp K h))⟩ : Hom K n (n-(j+1)))
  dsimp only at he
  rw [he,show n-j = 1+(n-(j+1)) by omega,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  simp [pderiv_X,Pi.single_apply]

omit [CharZero K] in
theorem prolong_hom (V : Op K n (j+1) →ₗ[K] Poly K n)
    (hom : ∀ q, IsHomogeneous (V q) (n-(j+1))) (hj : j+1 ≤ n) (q : Op K n j) :
    IsHomogeneous (prolong V q) (n-j) := by
  rw [show n-j = 1+(n-(j+1)) by omega]
  change IsHomogeneous (∑ g, X g * V (mulOp q (cellOp K g))) _
  apply IsHomogeneous.sum
  exact fun g _ => (isHomogeneous_X K g).mul (hom _)

theorem quad_lift (hn : 2 ≤ n) (V : Op K n (j+1) →ₗ[K] Poly K n)
    (hom : ∀ q, IsHomogeneous (V q) (n-(j+1)))
    (swap : ∀ (q : Op K n j) (g h : Cell n), pderiv h (V (mulOp q (cellOp K g))) =
      pderiv g (V (mulOp q (cellOp K h)))) (hj : j+1+2 ≤ n)
    (k : ∀ q, ∀ Q ∈ J_phys K n hn, act Q.val (V q) = 0)
    (q) (Q) (hQ : Q ∈ J_phys K n hn) : act Q.val (prolong V q) = 0 := by
  have hz (g) : pderiv g (act Q.val (prolong V q)) = 0 := by
    rw [← act_X,← act_mul,mul_comm,act_mul,act_X,prolong_d V hom swap (by omega),
      map_smul,k _ Q hQ,smul_zero]
  have he := euler (diff (show 2 ≤ n-j by omega) Q
    (⟨_,prolong_hom V hom (by omega) q⟩ : Hom K n (n-j)))
  simp only [diff_val,hz,mul_zero,sum_const_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))

theorem extend_letters (U V : Op K n (j+1) →ₗ[K] Poly K n)
    (agree : ∀ (q : Op K n j) g, U (mulOp q (cellOp K g)) = V (mulOp q (cellOp K g))) :
    U = V := by
  ext1 q
  let b : Cell n → Op K n j := fun g =>
    ⟨pderiv g q.val,by
      have h := act_homogeneous (show 1 ≤ j+1 by omega) (cellOp K g) (show Hom K n (j+1) from q)
      change (act (X g) q.val).IsHomogeneous _ at h
      rw [act_X,Nat.add_sub_cancel] at h;exact h⟩
  have eq : ∑ g, mulOp (b g) (cellOp K g) = ((j+1 : ℕ) : K) • q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,mulOp_val,Submodule.coe_smul_of_tower]
    change ∑ g, pderiv g q.val * X g = _
    simp_rw [mul_comm _ (X _)]
    exact euler (show Hom K n (j+1) from q)
  apply smul_right_injective _ (Nat.cast_ne_zero (R := K) |>.mpr (Nat.succ_ne_zero j))
  change ((j+1 : ℕ) : K) • U q = ((j+1 : ℕ) : K) • V q
  rw [← map_smul,← map_smul,← eq,map_sum,map_sum]
  exact sum_congr rfl fun _ _ => agree _ _

def Closed (V : Op K n j →ₗ[K] Poly K n) :=
  ∀ (r s : Op K n j) (g h : Cell n), r.val * X h = s.val * X g →
    pderiv h (V r) = pderiv g (V s)

theorem integrate (hn : 2 ≤ n) (hj : j+2 ≤ n) (V : Op K n j →ₗ[K] Poly K n)
    (hom : ∀ q, IsHomogeneous (V q) (n-j)) (closed : Closed V)
    (k : ∀ q, ∀ Q ∈ J_phys K n hn, act Q.val (V q) = 0) :
    ∃ c : K, ∀ q, V q = c • act q.val (target K n).val := by
  induction j with
  | zero =>
    let z : Op K n 0 := ⟨1,isHomogeneous_one _ _⟩
    have hV := hom z
    rw [Nat.sub_zero] at hV
    obtain ⟨a,ha⟩ := (mem_board_iff hn le_rfl (⟨_,hV⟩ : Hom K n n)).mpr (k z)
    have hv : a.val ∈ homogeneousSubmodule (Cell n) K (n-n) := a.property
    rw [show homogeneousSubmodule (Cell n) K (n-n) = 1 by rw [Nat.sub_self,homogeneousSubmodule_zero],Submodule.mem_one] at hv
    obtain ⟨c,hc⟩ := hv
    have he : V z = c • (target K n).val := by
      have ht := congrArg Subtype.val ha
      rw [polarMap_val,show a.val = c • (1 : Poly K n) from hc.symm.trans (by simp [smul_eq_C_mul]),
        map_smul,LinearMap.smul_apply,act_one] at ht
      exact ht.symm
    refine ⟨c,fun q => ?_⟩
    have hq : q.val ∈ homogeneousSubmodule (Cell n) K 0 := q.property
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at hq
    obtain ⟨d,hd⟩ := hq
    have eq : q = d • z := Subtype.ext (hd.symm.trans (by simp [z,smul_eq_C_mul]))
    rw [eq,map_smul,he,Submodule.coe_smul_of_tower,map_smul,LinearMap.smul_apply,smul_comm c]
    change _ = d • c • act 1 _
    rw [act_one]
  | succ j ih =>
    have swap (q : Op K n j) (g h : Cell n) :
        pderiv h (V (mulOp q (cellOp K g))) = pderiv g (V (mulOp q (cellOp K h))) :=
      closed _ _ _ _ (show q.val * X g * X h = q.val * X h * X g from mul_right_comm ..)
    have hcl : Closed (prolong V) := by
      intro r s g h he
      rw [prolong_d V hom swap (by omega),prolong_d V hom swap (by omega),
        show mulOp r (cellOp K h) = mulOp s (cellOp K g) from Subtype.ext he]
    obtain ⟨c,hc⟩ := ih (by omega) (prolong V) (prolong_hom V hom (by omega))
      hcl (quad_lift hn V hom swap hj k)
    let T := (act.flip (target K n).val).domRestrict (opSpace K n (j+1))
    let d := ((n-j : ℕ) : K)
    have ne : d ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have eq : d • V = c • T := by
      apply extend_letters
      intro q g
      have h := congrArg (pderiv g) (hc q)
      rw [prolong_d V hom swap (by omega),← act_X,map_smul,← act_mul,mul_comm (X g)] at h
      exact h
    refine ⟨d⁻¹*c,fun q => ?_⟩
    have e := LinearMap.congr_fun eq q
    change d • V q = c • act q.val (target K n).val at e
    rw [mul_smul,← e,inv_smul_smul₀ ne]

end PermExit1.F4_T.T
