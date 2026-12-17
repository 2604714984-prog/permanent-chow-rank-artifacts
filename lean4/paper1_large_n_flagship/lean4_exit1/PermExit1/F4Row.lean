module

public import PermExit1.F4Common

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def rowAct (t : Fin n → K) : Poly K n →ₗ[K] Poly K n where
  toFun F := ∑ g : Cell n, t g.1 • (X g * pderiv g F)
  map_add' F G := by simp [mul_add,smul_add,sum_add_distrib]
  map_smul' r F := by
    simp only [← Derivation.coeFn_coe,map_smul,mul_smul_comm,smul_sum,RingHom.id_apply]
    exact sum_congr rfl fun g _ => smul_comm _ _ _

theorem rowAct_mul (t : Fin n → K) (F G : Poly K n) :
    rowAct t (F*G) = rowAct t F * G + F * rowAct t G := by
  simp only [rowAct,LinearMap.coe_mk,AddHom.coe_mk,pderiv_mul,mul_add,smul_add,
    sum_add_distrib,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,mul_assoc]
  congr 1
  exact sum_congr rfl fun g _ => by rw [mul_left_comm]

theorem rowAct_X (t : Fin n → K) (a b : Fin n) :
    rowAct t (X (a,b)) = t a • X (a,b) := by
  simp [rowAct,pderiv_X,Pi.single_apply,smul_ite]

theorem rowAct_target (t : Fin n → K) :
    rowAct t (target K n).val = (∑ a, t a) • (target K n).val := by
  rw [target_apply,map_sum,smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  suffices ∀ E : Finset (Fin n), rowAct t (∏ a ∈ E, X (a,σ a)) =
      (∑ a ∈ E,t a) • ∏ a ∈ E, X (a,σ a) from this univ
  intro E
  induction E using Finset.induction_on with
  | empty => simp [rowAct]
  | @insert a E ha ih =>
    rw [prod_insert ha,sum_insert ha,rowAct_mul,rowAct_X,ih,smul_mul_assoc,mul_smul_comm,add_smul]

theorem diag_base (s : SigmaN n) (p : ZeroSum K n × ZeroSum K n) :
    diagonal (base K s) p = rowAct p.1.val (base K s) := by
  have hd (j : Fin n) : ∑ a, X (a,j) * pderiv (a,j) (base K s) = base K s := by
    simp only [factor_deriv,mul_smul_comm,← smul_mul_assoc,← sum_mul]
    exact factor_mul K s j
  simp only [diagonal,rowAct,LinearMap.coe_mk,AddHom.coe_mk,add_smul,sum_add_distrib]
  rw [add_eq_left,Fintype.sum_prod_type,sum_comm]
  simp_rw [← Finset.smul_sum,hd,← sum_smul, show ∑ j,p.2.val j = 0 from p.2.property,zero_smul]

def canonical (s : SigmaN n) (t : Fin n → K) : Repl K n :=
  fun j g => if g.2 = j then t g.1 * rowSign K s g.1 else 0

theorem canon_off (s : SigmaN n) (t : Fin n → K) : OffColumnZero (canonical s t) :=
  fun _ _ h _ => ite_eq_right h.symm

theorem canon_ratio (s : SigmaN n) (t : Fin n → K) (j a : Fin n) :
    ratio s (canonical s t) j a = t a := by simp [ratio,canonical,mul_assoc,rowSign_sq]

theorem canon_expand (s : SigmaN n) (t : Fin n → K) :
    expand s (canonical s t) = rowAct t (base K s) := by
  simp only [expand,rowAct,LinearMap.coe_mk,AddHom.coe_mk]
  conv_rhs => rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  simp [linear_apply,Fintype.sum_prod_type,canonical,ite_smul,factor_deriv,sum_mul,
    smul_smul]

theorem rowAct_at (s : SigmaN n) (t : Fin n → K) (a : Fin n) :
    atGrid (fun _ => spot K a) (rowAct t (base K s)) = (n : K) * t a * rowSign K s a ^ n := by
  rw [← canon_expand,at_word s _ (canon_off s t) (fun _ => a)]
  simp [canon_ratio]

theorem base_at (K : Type u) [Field K] (s : SigmaN n) (a : Fin n) :
    atGrid (fun _ => spot K a) (base K s) = rowSign K s a ^ n := by
  simp [atGrid,base_eq,spot]

variable [CharZero K]

theorem row_inj (n3 : 3 ≤ n) (s : SigmaN n) (u v : Fin n → K)
    (h : rowAct u (base K s) = rowAct v (base K s)) : u = v := by
  funext a
  have he := congrArg (atGrid (fun _ => spot K a)) h
  rw [rowAct_at,rowAct_at] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))
    (mul_right_cancel₀ (pow_ne_zero _ (sign_ne K s a)) he)

def action (s : SigmaN n) : ZeroSum K n →ₗ[K] Poly K n :=
  (diagonal (base K s)).comp (LinearMap.inl K _ _)

omit [CharZero K] in
theorem action_eq (s : SigmaN n) (u : ZeroSum K n) :
    action s u = rowAct u.val (base K s) := diag_base s (u,0)

def param (n3 : 3 ≤ n) (s : SigmaN n) : ZeroSum K n ≃ₗ[K] Y (base K s) :=
  LinearEquiv.ofBijective ((action s).codRestrict (Y (base K s))
    (fun u => ⟨(u,0),rfl⟩)) (by
      constructor
      · intro u v he
        have hh : action s u = action s v := congrArg Subtype.val he
        rw [action_eq,action_eq] at hh
        exact Subtype.ext (row_inj n3 s _ _ hh)
      · rintro ⟨_,p,rfl⟩
        exact ⟨p.1,Subtype.ext ((action_eq _ _).trans (diag_base _ _).symm)⟩)

theorem row_relation (n3 : 3 ≤ n) (t : Fin n → K) :
    ∑ s, signWeight K s • rowAct t (base K s) = (∑ a, t a) • (target K n).val := by
  rw [← rowAct_target,← glynn_sum K n (by omega),map_sum]
  exact sum_congr rfl fun s _ => (map_smul _ _ _).symm

end PermExit1.F4_Chi.Kernel
