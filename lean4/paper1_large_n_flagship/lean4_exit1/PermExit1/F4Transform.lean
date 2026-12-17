module

public import PermExit1.F4Char

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def turn (o : Bool) (g : Cell n) := pos o g.1 g.2
def rotate (o : Bool) : Equiv.Perm (Cell n) :=
  (show Function.Involutive (turn (n := n) o) by intro g; cases o <;> rfl).toPerm

def twist (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) : Poly K n →ₐ[K] Poly K n :=
  aeval fun g => (d g : K) • X (e g)

@[simp] theorem twist_X (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) (g : Cell n) :
    twist e d (X g) = (d g : K) • X (e g) := by simp [twist]

theorem twist_inv (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) :
    Function.LeftInverse (twist e.symm (fun g => (d (e.symm g))⁻¹)) (twist e d) := by
  have he : (twist e.symm (fun g => (d (e.symm g))⁻¹)).comp (twist e d) =
      AlgHom.id K (Poly K n) := by
    ext g
    simp [smul_smul]
  exact fun x => DFunLike.congr_fun he x

def changeVars (e : Equiv.Perm (Cell n)) (d : Cell n → Kˣ) : Poly K n ≃ₗ[K] Poly K n :=
  LinearEquiv.ofBijective (twist e d).toLinearMap
    ⟨(twist_inv e d).injective, by
      have h := twist_inv e.symm (fun g => (d (e.symm g))⁻¹)
      simp only [Equiv.symm_symm, Equiv.symm_apply_apply, inv_inv] at h
      exact h.surjective⟩

def base (K : Type u) [Field K] (s : SigmaN n) := (signTerm s (fun _ => (1 : Kˣ)) false).val

theorem base_eq (K : Type u) [Field K] (s : SigmaN n) :
    base K s = ∏ j, ∑ a, rowSign K s a • X (a,j) := by simp [base,signTerm_apply]

theorem twist_base (s : SigmaN n) (o : Bool) (d : Fin n → Kˣ) :
    twist (rotate o) (fun g => d g.1) (base K s) = (signTerm s d o).val := by
  simp only [base_eq,map_prod,map_sum,map_smul,twist_X,signTerm_apply,smul_smul]
  simp only [mul_comm (rowSign K s _) _]
  rfl

theorem twist_target (o : Bool) (d : Fin n → Kˣ) :
    twist (rotate o) (fun g => d g.1) (target K n).val =
      (∏ a, (d a : K)) • (target K n).val := by
  simp only [target_apply,map_sum,map_prod,twist_X,Finset.prod_smul,← Finset.smul_sum]
  cases o
  · rfl
  · congr 1
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ => ?_
    exact Fintype.prod_equiv σ _ _ fun a => by
      change X (σ a,a) = X (σ a,σ.symm (σ a))
      rw [Equiv.symm_apply_apply]

theorem G_ne (K : Type u) [Field K] [CharZero K] (n : ℕ) : (G n : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))

theorem weight_ne (K : Type u) [Field K] [CharZero K] (s : SigmaN n) :
    signWeight K s ≠ 0 :=
  div_ne_zero (prod_ne_zero_iff.mpr fun i _ => sign_ne K s i) (G_ne K n)

def selector (K : Type u) [Field K] (s : SigmaN n) (z : Fin n) (g : Cell n) :=
  (if g.1 = z then (1 : K) else 0) + if g.1 = g.2 then rowSign K s g.2 else 0

theorem select_base (K : Type u) [Field K] (s t : SigmaN n) (z : Fin n) (hz : z.val = 0) :
    eval₂Hom (RingHom.id K) (selector K t z) (base K s) =
      if s = t then (2 : K)^n else 0 := by
  have he (j : Fin n) :
      eval₂Hom (RingHom.id K) (selector K t z) (∑ a, rowSign K s a • X (a,j)) =
        1 + rowSign K s j * rowSign K t j := by
    simp [smul_eq_C_mul,selector,mul_add,sum_add_distrib,Char.sign_first K s z hz]
  rw [base_eq,map_prod]
  simp_rw [he]
  split
  · subst t; simp [rowSign_sq,one_add_one_eq_two]
  · rename_i hn
    obtain ⟨i,hi⟩ : ∃ i, s.val i ≠ t.val i := by
      by_contra! h; exact hn (Subtype.ext (funext h))
    apply prod_eq_zero (mem_univ i)
    cases a : s.val i <;> cases b : t.val i <;> simp_all [rowSign]

theorem base_free [CharZero K] (hn : 0 < n) (w : SigmaN n → K)
    (h : ∑ s, w s • base K s = 0) : ∀ s, w s = 0 := by
  intro s
  let z : Fin n := ⟨0,hn⟩
  have he := congrArg (eval₂Hom (RingHom.id K) (selector K s z)) h
  simp only [map_sum,smul_eq_C_mul,map_mul,eval₂Hom_C,RingHom.id_apply,
    select_base K _ _ z rfl,map_zero] at he
  simpa [mul_ite] using he

end PermExit1.F4_Chi
