module

public import PermExit1.F4Matrix
public import PermExit1.F4Complete

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def OneColumn (o : Bool) (P : Parent K n) (π : Equiv.Perm (Fin n)) :=
  ∀ j k, j ≠ k → ∀ a, P (π j) (pos o a k) = 0

def ColumnSlots (o : Bool) (P : Parent K n) := ∃ π, OneColumn o P π

def SameColumn (o : Bool) (F : Poly K n) :=
  ∀ j a b, pderiv (pos o a j) (pderiv (pos o b j) F) = 0

theorem pos_surj (o : Bool) (g : Cell n) : ∃ a j, pos o a j = g := by
  cases o
  · exact ⟨g.1,g.2,rfl⟩
  · exact ⟨g.2,g.1,rfl⟩

theorem entry_ne (o : Bool) (P : Parent K n) (nz : ∀ t, P t ≠ 0) (t) :
    ∃ j a, P t (pos o a j) ≠ 0 := by
  obtain ⟨g,hg⟩ := Function.ne_iff.mp (nz t)
  obtain ⟨a,j,rfl⟩ := pos_surj o g
  exact ⟨j,a,hg⟩

theorem column_entry (o : Bool) (P : Parent K n) (nz : ∀ t, P t ≠ 0)
    {π : Equiv.Perm (Fin n)} (hπ : OneColumn o P π) (j) :
    ∃ a, P (π j) (pos o a j) ≠ 0 := by
  obtain ⟨k,a,ha⟩ := entry_ne o P nz (π j)
  have he : j = k := by by_contra hn;exact ha (hπ j k hn a)
  exact ⟨a,he.symm ▸ ha⟩

variable [CharZero K]

theorem lower_zero (g : Cell n) (c : Cell n → K) (hc : c g ≠ 0)
    (F : Poly K n) (m : ℕ) (hm : 0 < m)
    (eq : C ((m : K) * c g) * F + (linear K n c).val * pderiv g F = 0)
    (k : ℕ) (hk : (pderiv g)^[k] F = 0) : F = 0 := by
  induction k generalizing m F with
  | zero => exact hk
  | succ k ih =>
    have he := congrArg (pderiv g) eq
    rw [map_add,map_zero,pderiv_mul,pderiv_C,zero_mul,zero_add,pderiv_mul,
      pderiv_linear,← add_assoc,← add_mul,← map_add] at he
    have hd : pderiv g F = 0 := by
      apply ih _ (m+1) (by omega)
      · rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul];exact he
      · exact (Function.iterate_succ_apply _ _ _).symm.trans hk
    rw [hd,mul_zero,add_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left (by simp [hc,hm.ne'])

theorem power_op (K : Type u) [Field K] (g : Cell n) (m : ℕ) : (X g : Poly K n)^m ∈ opSpace K n m := by
  change ((X g : Poly K n)^m).IsHomogeneous m
  simpa only [one_mul] using (isHomogeneous_X K g).pow m

theorem first_kill (P : Parent K n) (S : Finset (Fin n)) (t : Fin n) (_ht : t ∈ S)
    (g : Cell n) (hg : P t g ≠ 0) (m : ℕ) (hm : 0 < m)
    (eq : C ((m : K) * P t g) * (subprod P (S.erase t)).val +
      (linear K n (P t)).val * pderiv g (subprod P (S.erase t)).val = 0)
    (nz : ∀ i, P i ≠ 0) : False := by
  have he := lower_zero g (P t) hg _ m hm eq ((S.erase t).card + 1) (by
    rw [← act_X_pow]
    exact act_over (Nat.lt_succ_self _) ⟨_,power_op K g _⟩ (subprod P _))
  have hne : (subprod P (S.erase t)).val ≠ 0 := by
    simp [subprod,prod_ne_zero_iff,nz]
  exact hne he

theorem single_support (P : Parent K n) (nz : ∀ t, P t ≠ 0) (o : Bool)
    (kill : SameColumn o (term P).val) {t u : Fin n} (tu : t ≠ u) (a b j : Fin n)
    (ht : P t (pos o a j) ≠ 0) : P u (pos o b j) = 0 := by
  let g := pos o a j
  let f := pos o b j
  let S := univ.erase t
  let G := subprod P S
  have hp : (term P).val = (linear K n (P t)).val * G.val :=
    (mul_prod_erase _ (fun i => (linear K n (P i)).val) (mem_univ t)).symm
  have hg : pderiv g G.val = 0 := by
    have he := kill j a a
    rw [hp,pderiv_mul,pderiv_linear,map_add,pderiv_mul,pderiv_C,zero_mul,zero_add,
      pderiv_mul,pderiv_linear,← add_assoc,← add_mul,← map_add] at he
    refine lower_zero g (P t) ht _ 2 (by decide) ?_ S.card ?_
    · rw [Nat.cast_ofNat,two_mul];exact he
    · rw [← Function.iterate_succ_apply,← act_X_pow]
      exact act_over (Nat.lt_succ_self _) ⟨_,power_op K g _⟩ G
  have hf : pderiv f G.val = 0 := by
    have he : pderiv f (pderiv g (term P).val) = 0 := kill j b a
    rw [hp,pderiv_mul,pderiv_linear,hg,mul_zero,add_zero,pderiv_mul,pderiv_C,
      zero_mul,zero_add] at he
    exact (mul_eq_zero.mp he).resolve_left (by simpa using ht)
  have hu : u ∈ S := mem_erase.mpr ⟨tu.symm,mem_univ _⟩
  have hs : G.val = (linear K n (P u)).val * (subprod P (S.erase u)).val :=
    (mul_prod_erase S (fun i => (linear K n (P i)).val) hu).symm
  rw [hs,pderiv_mul,pderiv_linear] at hf
  by_contra hn
  exact first_kill P S u hu f hn 1 (by decide) (by simpa using hf) nz

theorem column_slots (P : Parent K n) (nz : ∀ t, P t ≠ 0) (o : Bool)
    (kill : SameColumn o (term P).val) : ColumnSlots o P := by
  choose f a ha using entry_ne o P nz
  have hi : Function.Injective f := by
    intro t u he
    by_contra ne
    exact ha u (single_support P nz o kill ne (a t) (a u) (f u) (by rw [← he];exact ha t))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm,fun j k jk b => ?_⟩
  have h := ha (e.symm k)
  rw [show f (e.symm k) = k from e.apply_symm_apply _] at h
  exact single_support P nz o kill (e.symm.injective.ne jk.symm) _ b k h

end PermExit1.F4_0
