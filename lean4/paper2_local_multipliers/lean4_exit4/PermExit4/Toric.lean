module
public import PermExit4.Triangle

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

abbrev Index (n : ℕ) := Route n × Route n
abbrev Torus (K : Type*) [Field K] (n : ℕ) := Scale K n × Scale K n
abbrev Coeff (K : Type*) (n : ℕ) := Index n → K

def matching (q : Index n) := Bijective q.1 ∧ Bijective q.2

open scoped Classical in
def target (K : Type*) [Field K] (n : ℕ) : Coeff K n := fun q => if matching q then 1 else 0

def character (x : Torus K n) (q : Index n) := ratio x.1 q.1 * ratio x.2 q.2

def scaleWord (F : Coeff K n) (x : Torus K n) (l : K) : Coeff K n :=
  fun q => l * F q * (↑(∏ i, x.1 (q.1 i)) : K) * (↑(∏ i, x.2 (q.2 i)) : K)

def normalize (F : Coeff K n) (c : K) (m : ℕ) (x : Torus K n) : Coeff K n :=
  fun q => F q / ((m : K)*c) * (character x q : K)

def supported (F : Coeff K n) (c : K) :=
  c ≠ 0 ∧ (∀ q, matching q → F q = c) ∧ ∀ r, F (r,id) ≠ 0

variable {F : Coeff K n} {c : K}

theorem char_match (x : Torus K n) {q : Index n} (h : matching q) : character x q = 1 := by
  rw [character,ratio_perm _ h.1,ratio_perm _ h.2,one_mul]

theorem scale_normalize (x : Torus K n) :
    normalize F c m x = scaleWord F x
      ((m : K) * c * ↑(∏ i, x.1 i) * ↑(∏ i, x.2 i))⁻¹ := by
  funext q
  simp only [normalize,scaleWord,character,ratio,div_eq_mul_inv,Units.val_mul,
    Units.val_inv_eq_inv_val,mul_inv_rev]
  ring

theorem toric_lower {G : Coeff K (n+1)} (hs : supported G c)
    (x : Fin m → Torus K (n+1)) (l : Fin m → K)
    (he : ∑ i, scaleWord G (x i) (l i) = target K (n+1)) : 2^n ≤ m := by
  classical
  let γ := fun i => l i * c * (↑(∏ j, (x i).1 j) : K) * (↑(∏ j, (x i).2 j) : K)
  have hdiag : ∑ i, γ i = 1 := by
    have h := congrFun he (id,id)
    rw [Finset.sum_apply] at h
    have hd : matching ((id,id) : Index (n+1)) := ⟨bijective_id,bijective_id⟩
    simpa only [scaleWord,hs.2.1 _ hd,id_eq,target,ite_eq_left hd] using h
  refine triangular_bound γ (fun i => (x i).1) ?_
  intro A B hle
  by_cases h : A = B
  · subst B; simpa [triangular] using hdiag
  rw [ite_eq_right h]
  obtain ⟨r,hr,hR⟩ := upper_route (K := K) A B h hle
  have hz := congrFun he (r,id)
  rw [Finset.sum_apply,target,ite_eq_right (show ¬matching (r,id) from fun h => hr h.1)] at hz
  apply mul_left_cancel₀ (hs.2.2 r)
  rw [mul_zero,triangular,mul_sum,← mul_zero c,← hz,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← hR]
  simp only [γ,ratio,scaleWord,id_eq,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val]
  have hn := mul_inv_cancel₀ (∏ j, (x i).1 j).ne_zero
  linear_combination (G (r,id) * l i * c * ↑(∏ j, (x i).2 j) *
    ↑(∏ j, (x i).1 (r j))) * hn

theorem char_mul (x y : Torus K n) (q : Index n) :
    character (x*y) q = character x q * character y q := by
  simp only [character,ratio,Prod.fst_mul,Prod.snd_mul,Pi.mul_apply,prod_mul_distrib,
    div_eq_mul_inv,mul_inv_rev]
  ac_rfl

theorem ratio_missing [CharZero K] {r : Route n} (h : ¬ Bijective r) :
    ∃ a : Scale K n, ratio a r ≠ 1 := by
  rw [Fintype.bijective_iff_surjective_and_card] at h
  have hn : ¬Surjective r := fun he => h ⟨he,rfl⟩
  unfold Surjective at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  let u := Units.mk0 (2 : K) (by norm_num)
  refine ⟨fun i => if i = j then u else 1,?_⟩
  have he : u ≠ 1 := fun hu => (by norm_num : (2 : K) ≠ 1) (congrArg Units.val hu)
  simp [ratio,hj,he]

theorem char_separate [CharZero K] {q : Index n} (h : ¬matching q) :
    ∃ x : Torus K n, character x q ≠ 1 := by
  by_cases hr : Bijective q.1
  · obtain ⟨a,ha⟩ := ratio_missing (K := K) (fun e => h ⟨hr,e⟩)
    exact ⟨(1,a),by simpa [character,ratio_perm _ hr] using ha⟩
  · obtain ⟨a,ha⟩ := ratio_missing (K := K) hr
    exact ⟨(a,1), by simpa [character,ratio] using ha⟩

end PermExit4

