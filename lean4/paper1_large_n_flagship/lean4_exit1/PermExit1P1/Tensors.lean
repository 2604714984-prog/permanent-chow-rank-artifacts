module

public import PermExit1P1.Khintchine

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1


variable {I J Ω Γ : Type} [Fintype I] [Fintype J] [Fintype Ω] [Fintype Γ]
  {p l C D : ℝ}

theorem momentMinkowski (hp : 1 ≤ p) (hC : 0 ≤ C) (f : I → Ω → ℝ)
    (hf : ∀ i w, 0 ≤ f i w) (g : I → ℝ) (hg : ∀ i, 0 ≤ g i)
    (hb : ∀ i, ∑ w, (f i w)^p ≤ C*(g i)^p) :
    ∑ w, (∑ i, f i w)^p ≤ C*(∑ i, g i)^p := by
  classical
  have hp' : 0 < p := by linarith
  have aux (s : Finset I) :
      (∑ w, (∑ i ∈ s, f i w)^p)^(1/p) ≤ C^(1/p)*(∑ i ∈ s, g i) := by
    induction s using Finset.induction_on with
    | empty => simp [Real.zero_rpow hp'.ne', Real.zero_rpow (by positivity : p⁻¹ ≠ 0)]
    | @insert i s hi ih =>
      simp only [sum_insert hi,mul_add]
      refine (Real.Lp_add_le_of_nonneg univ (f := f i) (g := fun w => ∑ j ∈ s, f j w)
        hp (fun _ _ => hf ..) (fun _ _ => sum_nonneg fun _ _ => hf ..)).trans (add_le_add ?_ ih)
      have e := Real.rpow_le_rpow (sum_nonneg fun w _ => Real.rpow_nonneg (hf i w) _)
        (hb i) (show 0 ≤ 1/p by positivity)
      rwa [Real.mul_rpow hC (Real.rpow_nonneg (hg i) _), one_div,
        Real.rpow_rpow_inv (hg i) hp'.ne', ← one_div] at e
  have hn : 0 ≤ ∑ i, g i := sum_nonneg fun _ _ => hg _
  have h := aux univ
  rw [← Real.rpow_le_rpow_iff (sum_nonneg fun w _ => Real.rpow_nonneg
    (sum_nonneg fun _ _ => hf _ w) _) (by positivity) (show 0 < 1/p by positivity),
    Real.mul_rpow hC (by positivity), one_div,Real.rpow_rpow_inv hn hp'.ne']
  simpa only [one_div] using h

def chaos (X : Ω → I → ℂ) (a : I → ℂ) (w : Ω) := ∑ i, X w i * a i

def MomentBound (l C : ℝ) (X : Ω → I → ℂ) : Prop :=
  ∀ a, ∑ w, ‖chaos X a w‖^l ≤ C * (energy a)^(l/2)

theorem productMoment (hl : 2 ≤ l) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {X : Ω → I → ℂ} {Y : Γ → J → ℂ} (hx : MomentBound l C X) (hy : MomentBound l D Y)
    (a : I → J → ℂ) :
    (∑ w, ∑ t, ‖∑ i, X w i * chaos Y (a i) t‖^l) ≤
      C*D * (∑ i, energy (a i))^(l/2) := by
  rw [sum_comm, mul_assoc]
  refine (sum_le_sum (fun t _ => hx (fun i => chaos Y (a i) t))).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc
  refine momentMinkowski (by linarith) hd (fun i t => ‖chaos Y (a i) t‖^2)
    (fun _ _ => sq_nonneg _) _ (fun i => sum_nonneg fun _ _ => sq_nonneg _) ?_
  intro i
  simp only [← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hy _

abbrev Index (N d : ℕ) := Fin d → Fin N
abbrev GroupSigns (N d : ℕ) := Fin d → Fin N → Bool

def signTensor (N d : ℕ) (e : GroupSigns N d) (i : Index N d) : ℂ :=
  ∏ j, (signR (e j (i j)):ℂ)

def momentCost (N d : ℕ) (l : ℝ) :=
  (Fintype.card (GroupSigns N d):ℝ)*((4*√l)^l)^d

theorem tensorMoment (N d : ℕ) (hl : 2 ≤ l) :
    MomentBound l (momentCost N d l) (signTensor N d) := by
  induction d with
  | zero =>
    intro a
    simp only [chaos,signTensor,energy,momentCost, Fintype.sum_unique,Fintype.prod_empty,
      one_mul,pow_zero,mul_one,Fintype.card_unique,Nat.cast_one,
      ← Real.rpow_natCast_mul (norm_nonneg _),Nat.cast_ofNat,
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact le_rfl
  | succ d ih =>
    intro a
    let X := fun (e : Fin N → Bool) (i : Fin N) => (signR (e i):ℂ)
    let b := fun i (j : Index N d) => a (Fin.cons i j)
    have hx : MomentBound l ((Fintype.card (Fin N → Bool):ℝ)*(4*√l)^l) X :=
      fun v => signMoment hl v
    have hb := productMoment hl (by positivity) (by unfold momentCost; positivity) hx ih b
    have eq (e : Fin N → Bool) (t : GroupSigns N d) :
        chaos (signTensor N (d+1)) a (Fin.cons e t) =
          ∑ i, X e i * chaos (signTensor N d) (b i) t := by
      unfold chaos
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N)), Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun j _ => ?_
      unfold signTensor
      rw [Fin.prod_univ_succ]
      simp [Fin.consEquiv_apply,X,b,mul_assoc]
    have he : energy a = ∑ i, energy (b i) := by
      unfold energy
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N)), Fintype.sum_prod_type]
      rfl
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Fin N → Bool)),
      Fintype.sum_prod_type, he]
    simp only [Fin.consEquiv_apply,eq]
    refine hb.trans (le_of_eq ?_)
    unfold momentCost GroupSigns
    simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,pow_succ]
    ring

end Perm86.P1
