module
public import PermExit1P1.MomentTools

@[expose] public section
open Finset Real Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
noncomputable section
namespace Perm86.P1

variable {N d : ℕ} {p : ℝ}

abbrev Bits (N : ℕ) := Fin N → Bool

def orderedSites (A : Slice N d) : Fin d ↪ Fin N :=
  (Fintype.equivFinOfCardEq (show Fintype.card A.val = d by simp [A.property])).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

theorem orderedProd (A : Slice N d) (f : Fin N → ℂ) :
    ∏ i, f (orderedSites A i) = ∏ i ∈ A.val, f i := by
  rw [← prod_attach A.val]
  exact Equiv.prod_comp (Fintype.equivFinOfCardEq
    (show Fintype.card A.val = d by simp [A.property])).symm (fun i => f i.val)

def orderedIndex (N d : ℕ) : Slice N d ↪ Index N d where
  toFun A := orderedSites A
  inj' := by
    intro A B e
    have im (S : Slice N d) : univ.image (orderedSites S) = S.val := by
      apply eq_of_subset_of_card_le
      · intro i hi
        obtain ⟨k,_,rfl⟩ := mem_image.mp hi
        exact ((Fintype.equivFinOfCardEq (show Fintype.card S.val = d by
          simp [S.property])).symm k).property
      rw [card_image_of_injective _ (orderedSites S).injective,card_univ,Fintype.card_fin,S.property]
    exact Subtype.ext ((im A).symm.trans ((congrArg (fun f => univ.image f) e).trans (im B)))

def paritySign (e : Bits N) (A : Slice N d) := ∏ i ∈ A.val, (signR (e i):ℂ)

def twist (z : Bits N) : Equiv.Perm (Bits N) :=
  Function.Involutive.toPerm (fun e i => if z i then e i else !(e i)) (by
    intro e; funext i; cases h : z i <;> simp [h])

theorem parityTwist (z e : Bits N) (A : Slice N d) :
    paritySign (twist z e) A = paritySign e A * paritySign z A := by
  rw [paritySign,paritySign,paritySign,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    change (signR (if z i then e i else !(e i)):ℂ) = _
    cases z i <;> cases e i <;> norm_num [signR]

theorem parityNorm (e : Bits N) (A : Slice N d) : ‖paritySign e A‖ = 1 := by
  rw [paritySign,norm_prod]
  exact prod_eq_one fun i _ => by cases e i <;> simp [signR]

def chaosScale (d : ℕ) (p : ℝ) := (d:ℝ)^d * (4*√p)^d

theorem coloredParity (hp : 2 ≤ p) (a : Slice N d → ℂ) (c : Fin N → Fin d) :
    LBound p ((4*√p)^d * √(energy a))
      (fun e : Bits N => ∑ A, (survives (orderedSites A) c:ℂ) * (paritySign e A * a A)) := by
  classical
  have hp' : 0 < p := by linarith
  refine LBound.permute _ (fun z : GroupSigns N d => twist (fun i => z (c i) i))
    (by positivity) fun e => ?_
  let b := fun A => (survives (orderedSites A) c:ℂ) * (paritySign e A * a A)
  let E := orderedIndex N d
  have hb : energy b ≤ energy a := by
    apply sum_le_sum
    intro A _
    simp only [b,norm_mul,parityNorm,one_mul,survives]
    split <;> simp
  have eq (z : GroupSigns N d) :
      (∑ A, (survives (orderedSites A) c:ℂ) *
        (paritySign (twist (fun i => z (c i) i) e) A * a A)) =
      chaos (signTensor N d) (coordinate E *ᵥ b) z := by
    have he : signTensor N d z ᵥ* coordinate E = signTensor N d z ∘ E := by
      ext i
      simp [coordinate,vecMul,dotProduct]
    change _ = signTensor N d z ⬝ᵥ (coordinate E *ᵥ b)
    rw [dotProduct_mulVec,he,dotProduct]
    refine sum_congr rfl fun A _ => ?_
    rw [parityTwist]
    by_cases h : ∀ k, c (orderedSites A k) = k
    · have h1 : paritySign (fun i => z (c i) i) A = signTensor N d z (E A) := by
        rw [paritySign,← orderedProd]
        simp only [h]
        rfl
      rw [h1,Function.comp_apply]
      unfold b
      ring
    simp [b,survives,h]
  unfold LBound
  simp only [eq]
  refine ⟨by positivity,fun _ => norm_nonneg _, (tensorMoment N d hp _).trans ?_⟩
  rw [pushEnergy,Real.mul_rpow (by positivity : 0 ≤ (4*√p)^d) (by positivity),momentCost,
    Real.sqrt_eq_rpow (energy a),← Real.rpow_mul (energyNonneg _),
    ← Real.rpow_natCast_mul (by positivity : 0 ≤ 4*√p),mul_comm (d:ℝ),Real.rpow_mul_natCast
    (by positivity : 0 ≤ 4*√p),show (1:ℝ)/2*p=p/2 by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (energyNonneg b) hb (by positivity)) (by positivity)) (by positivity)

theorem sliceChaos (hp : 2 ≤ p) (a : Slice N d → ℂ) :
    LBound p (chaosScale d p * √(energy a)) (fun e => chaos paritySign a e) := by
  by_cases hd : d = 0
  · subst d
    let : Unique (Slice N 0) :=
      ⟨⟨⟨∅,rfl⟩⟩,fun A => Subtype.ext (card_eq_zero.mp A.property)⟩
    simpa [chaos,paritySign,chaosScale,energy,show (default : Slice N 0).val = ∅ from rfl]
      using (LBound.const (Ω := Bits N) p (a default))
  have hd' : 0 < d := by omega
  let : Nonempty (Fin d) := ⟨⟨0,hd'⟩⟩
  let m : ℝ := Fintype.card (Fin N → Fin d)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let r := (d:ℝ)^d/m
  have hr : 0 ≤ r := by unfold r; positivity
  have t := (boundSum (by linarith : 1 ≤ p) univ _ _ (fun c _ => coloredParity hp a c)).scale
    (r:ℂ)
  have h1 (A : Slice N d) : (r:ℂ) * ∑ c, (survives (orderedSites A) c:ℂ) = 1 := by
    rw [← Complex.ofReal_sum,← Complex.ofReal_mul,← Complex.ofReal_one]
    congr 1
    have hh := colorSurvival (orderedSites A) hd'
    change _ / m = _ at hh
    rw [div_mul_eq_mul_div,mul_div_assoc,hh,mul_inv_cancel₀ (by positivity)]
  have he (e : Bits N) : (r:ℂ) * (∑ c, ∑ A, (survives (orderedSites A) c:ℂ) *
      (paritySign e A * a A)) = chaos paritySign a e := by
    rw [sum_comm,Finset.mul_sum]
    simp_rw [← Finset.sum_mul,← mul_assoc,h1,one_mul]
    rfl
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr] at t
  convert t using 1
  change _ = r*(m*_)
  unfold chaosScale r
  field_simp

end Perm86.P1
