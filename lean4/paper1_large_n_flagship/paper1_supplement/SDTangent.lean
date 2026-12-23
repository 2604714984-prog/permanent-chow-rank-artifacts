import PermExit1.F4Coords

/-! Equation (49) before imposing the joint relation.
The replacements can use every cell of the board. -/
noncomputable section
namespace Paper1.Tangent
open PermExit1 PermExit1.F4_0 PermExit1.F4_Chi PermExit1.F4_Chi.Kernel MvPolynomial Finset
universe u
set_option maxHeartbeats 1600000
variable {K : Type u} [Field K] {n : ℕ}

private def coeffs (K : Type u) [Field K] (s : SigmaN n) (j : Fin n) : Cell n → K :=
  signParent s (fun _ => (1 : Kˣ)) false j

private theorem as_linear (s : SigmaN n) (j : Fin n) :
    (linear K n (coeffs K s j)).val = factor K s j := by
  simp [coeffs,linear_apply,Fintype.sum_prod_type,signParent,ite_smul,factor]

private theorem at_first (s : SigmaN n) (z : Fin n) (hz : z.val = 0) (j k : Fin n) :
    coeffs K s k (z,j) = if j = k then 1 else 0 := by
  simp [coeffs,signParent,PermExit1.F4_Chi.Char.sign_first K s z hz]

private theorem term_ne (s : SigmaN n) (z : Fin n) (hz : z.val = 0) (j : Fin n) :
    factor K s j ≠ 0 := by
  rw [← as_linear]
  intro h
  have e : coeffs K s j = 0 :=
    (linear K n).injective (by rw [map_zero]; exact Subtype.ext h)
  have a := at_first (K := K) s z hz j j
  simp [e] at a

theorem normalized_unique (s : SigmaN n) (z : Fin n) (hz : z.val = 0)
    {b c : K} {h g : Repl K n}
    (hh : ∀ j, h j (z,j) = 0) (hg : ∀ j, g j (z,j) = 0)
    (eq : normal s b h = normal s c g) : b = c ∧ h = g := by
  have he : h = g := by
    funext j
    let ev := aeval (R := K) (fun p : Cell n =>
      (X p : Poly K n) - if p = (z,j) then factor K s j else 0)
    have ef (k : Fin n) : ev (factor K s k) = if j = k then 0 else factor K s k := by
      conv_lhs => rw [← as_linear]
      rw [show ev _ = _ from linear_substitute (coeffs K s k) (z,j) (factor K s j),
        as_linear,at_first s z hz j k]
      by_cases q : j = k <;> simp [q]
    have eb : ev (base K s) = 0 := by
      rw [base_eq,map_prod]
      exact prod_eq_zero (mem_univ j) ((ef j).trans (ite_eq_left rfl))
    have eo : ev (omitCol K s j) = omitCol K s j := by
      rw [omitCol,map_prod]
      exact prod_congr rfl fun k hk => (ef k).trans (ite_eq_right (mem_erase.mp hk).1.symm)
    have eval_normal (a : K) (v : Repl K n) (hv : v j (z,j) = 0) :
        ev (normal s a v) = (linear K n (v j)).val * omitCol K s j := by
      rw [normal,map_add,map_smul,eb,smul_zero,zero_add,expand,map_sum,sum_eq_single_of_mem j (mem_univ _)]
      · rw [map_mul,eo,show ev _ = _ from linear_substitute (v j) (z,j) (factor K s j),
          hv,zero_smul,sub_zero]
      intro k _ hk
      have e : ev (omitCol K s k) = 0 := by
        rw [omitCol,map_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨hk.symm,mem_univ _⟩) (by simp [ef])
      rw [map_mul,e,mul_zero]
    have ne : omitCol K s j ≠ 0 := prod_ne_zero_iff.mpr fun k _ => term_ne s z hz k
    apply (linear K n).injective
    exact Subtype.ext (mul_right_cancel₀ ne
      ((eval_normal _ _ (hh j)).symm.trans ((congrArg ev eq).trans (eval_normal _ _ (hg j)))))
  subst g
  have nb : base K s ≠ 0 := by
    rw [base_eq]
    exact prod_ne_zero_iff.mpr fun k _ => term_ne s z hz k
  exact ⟨smul_left_injective K nb (add_right_cancel eq),rfl⟩

theorem normalized_exists (s : SigmaN n) (z : Fin n) (hz : z.val = 0)
    (x : Poly K n) (hx : x ∈ T (base K s)) :
    ∃ b : K, ∃ h : Repl K n, (∀ j, h j (z,j) = 0) ∧ x = normal s b h := by
  obtain ⟨v,rfl⟩ := expansion s x hx
  let a := fun j => v j (z,j)
  let h := fun j => v j - a j • coeffs K s j
  refine ⟨∑ j, a j,h,fun j => by simp [h,at_first s z hz,a],?_⟩
  rw [normal,expand,expand,sum_smul,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  dsimp only [h]
  rw [map_sub,map_smul,Submodule.coe_sub,Submodule.coe_smul_of_tower,as_linear,
    sub_mul,smul_mul_assoc,factor_mul,add_sub_cancel]

end Paper1.Tangent
