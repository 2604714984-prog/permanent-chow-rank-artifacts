module

public import PermExit1P1.FinMoment
public import PermExit1P1.MaskStack

@[expose] public section

open Finset Matrix Module Real
open scoped ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1



variable {N m : ℕ} {l : ℝ}

theorem adjContract {I J : Type} [Fintype I] [Fintype J]
    (M : Matrix I J ℂ) (h : contractive M) : contractive Mᴴ := by
  classical
  have ha : (1-Mᴴ*M).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (by simp [IsHermitian]) fun z => ?_
    rw [sub_mulVec,one_mulVec,dotProduct_sub,← mulVec_mulVec,dotProduct_mulVec,
      ← star_mulVec,energyPair,energyPair,sub_nonneg]
    exact_mod_cast h z
  have he := ha.mul_mul_conjTranspose_same M
  have h2 := (posSemidef_conjTranspose_mul_self (1-M*Mᴴ)).add he
  rw [conjTranspose_sub,conjTranspose_one,conjTranspose_mul,conjTranspose_conjTranspose] at h2
  have eq : (1-M*Mᴴ)*(1-M*Mᴴ)+ M*(1-Mᴴ*M)*Mᴴ = 1-M*Mᴴ := by
    rw [sub_mul,one_mul,mul_sub,mul_one,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    abel
  rw [eq] at h2
  exact psdContract _ (by rw [conjTranspose_conjTranspose]; exact h2)

def signsVector (e : Fin N → Bool) (i : Fin N) : ℂ := signR (e i)

theorem linearRow (hl : 2 ≤ l) (M : Matrix (Fin N) (Fin N) ℂ) (hm : contractive M)
    (z : Fin N → ℂ) {B : ℝ} (hb : energy z ≤ B) :
    ∑ e, ‖star z ⬝ᵥ (M *ᵥ signsVector e)‖^l ≤
      Fintype.card (Fin N → Bool) * (4*√l)^l * B^(l/2) := by
  have eq (e) : star z ⬝ᵥ (M *ᵥ signsVector e) = rad (star (Mᴴ *ᵥ z)) e := by
    rw [dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]
    simp [rad,signsVector,dotProduct,mul_comm]
  simp only [eq]
  have h : energy (star (Mᴴ *ᵥ z)) ≤ B := by simpa [energy] using (adjContract M hm z).trans hb
  exact (signMoment hl _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (energyNonneg _) h (by linarith)) (by positivity))

theorem probeMoment (hl : 2 ≤ l) (M : Matrix (Fin N) (Fin N) ℂ) (hm : contractive M)
    (j : Fin N) :
    let m := j.val + 1
    ∑ e, (((m:ℝ))*height (M *ᵥ signsVector e) j)^l ≤
      (N.choose m:ℝ)*4^m * (Fintype.card (Fin N → Bool) * (4*√l)^l * (2*(m:ℝ))^(l/2)) := by
  intro m
  let F (e) (A : Slice N m) (d : A.val → Phase) :=
    ‖star (probe A d) ⬝ᵥ (M *ᵥ signsVector e)‖^l
  have hp (e A d) : 0 ≤ F e A d := by unfold F; positivity
  have h (e) : ((m:ℝ)*height (M *ᵥ signsVector e) j)^l ≤
      ∑ A : Slice N m, ∑ d : A.val → Phase, F e A d := by
    obtain ⟨A,d,h1⟩ := probeWitness (M *ᵥ signsVector e) j
    rw [← Nat.cast_add_one] at h1
    refine (Real.rpow_le_rpow (by unfold height;positivity) h1 (by linarith : 0 ≤ l)).trans ?_
    exact (single_le_sum (f := F e A) (fun _ _ => hp ..) (mem_univ d)).trans
      (single_le_sum (f := fun a : Slice N m => ∑ d, F e a d)
        (fun _ _ => sum_nonneg fun _ _ => hp ..) (mem_univ A))
  refine (sum_le_sum fun e _ => h e).trans ?_
  rw [sum_comm]
  let L := (Fintype.card (Fin N → Bool):ℝ) * (4*√l)^l * (2*(m:ℝ))^(l/2)
  calc
    _ ≤ ∑ A : Slice N m, ∑ _d : A.val → Phase, L := by
      refine sum_le_sum fun A _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun d _ => linearRow hl M hm _ (probeEnergy A d).le
    _ = _ := by
      simp [Phase,show ∀ A : Slice N m, A.val.card = m from fun A => A.property,
        L,mul_assoc]

theorem heightMoment (hl : 2 ≤ l) (M : Matrix (Fin N) (Fin N) ℂ) (hm : contractive M)
    (j : Fin N) :
    FinMoment l (rowCost N (j.val+1) l) (fun e => height (M *ᵥ signsVector e) j) := by
  let m := j.val+1
  let p := rankPower N m l
  have hl' : 0 < l := by linarith
  have hmp : 0 < m := by unfold m;omega
  have hmn : m ≤ N := j.isLt
  have hp : l ≤ p := by unfold p rankPower; exact le_add_of_nonneg_right (by positivity)
  have hp' := hl'.trans_le hp
  have h := probeMoment (hl.trans hp) M hm j
  have hc := rankCount hmp hmn hl'.le
  refine FinMoment.mono (p := p) ⟨by unfold rowCost;positivity,fun e => norm_nonneg _,?_⟩ hl' hp
  have hv (e) : 0 ≤ height (M *ᵥ signsVector e) j := norm_nonneg _
  change ∑ e, ((m:ℝ)*height (M *ᵥ signsVector e) j)^p ≤
    (N.choose m:ℝ)*4^m * ((Fintype.card (Fin N → Bool):ℝ) *
      (4*√p)^p * (2*(m:ℝ))^(p/2)) at h
  simp only [Real.mul_rpow (Nat.cast_nonneg m) (hv _),← Finset.mul_sum] at h
  refine (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ)^p)).mp (h.trans
    ((mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_))
  change exp p * _ ≤ (m:ℝ)^p * (Fintype.card (Fin N → Bool)*(rowCost N m l)^p)
  have e : rowCost N m l ^ p =
      exp p * (4*√p)^p * (2*(m:ℝ))^(p/2) / (m:ℝ)^p := by
    change (exp 1 * (4*√p) * √(2*(m:ℝ)) / (m:ℝ))^p = _
    rw [Real.div_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),← exp_mul,one_mul,
      Real.sqrt_eq_rpow (2*(m:ℝ)),← Real.rpow_mul (by positivity : (0:ℝ) ≤ 2*m),
      show (1:ℝ)/2*p = p/2 by ring]
  rw [e]
  exact le_of_eq (by field_simp)

end Perm86.P1
