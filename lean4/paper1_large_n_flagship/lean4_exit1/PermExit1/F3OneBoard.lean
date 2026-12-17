module

public import PermExit1.F3Derived

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Board MvPolynomial

variable {K : Type*} [Field K] {n p ℓ b : ℕ} {ι : Type*}
    {L : ι → Parent K n} {n2 : 2 ≤ n} {a : EvalFamily L n2} {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)


def boardDir (D : At n b) (c : Cells D → K) : Op K n 1 :=
  ∑ g, c g • cellOp K (cell g)

theorem kernelDir (D : At n b) (hb : n < b^2) (P : Parent K n) (hn : 1 ≤ n) :
    ∃ c : Cells D → K, (∃ g, c g ≠ 0) ∧ phi P 1 hn (boardDir D c) = 0 := by
  let v (g : Cells D) := phi P 1 hn (cellOp K (cell g))
  have h : ¬ LinearIndependent K v := by
    intro hli
    have e := hli.fintype_card_le_finrank
    rw [layer_finrank,Nat.choose_one_right] at e
    exact hb.not_ge (by simpa [Cells,D.1.property,D.2.property,pow_two] using e)
  rw [Fintype.linearIndependent_iff] at h
  push Not at h
  obtain ⟨c,hc,g,hg⟩ := h
  exact ⟨c,⟨g,hg⟩,by rw [boardDir,map_sum];simp_rw [map_smul];exact hc⟩

def generators (wf : WitnessFamily B) (x : a.columns p) : Prop :=
  (∃ z : ker B.E, x = z.val.val) ∨
  ∃ (i : B.high) (u : wf.U i), x = (B.Hlift (insertAt L B.high p (by omega) i u.val)).val

def Sdagger (wf : WitnessFamily B) : Submodule K (Hom K n (n-p)) :=
  Submodule.span K ((targetRead a p (by omega)) '' {x | generators B wf x})

theorem generatorDir [CharZero K] (D : At n b) (hb : n < b^2) (wf : WitnessFamily B)
    (x : a.columns p) (hx : generators B wf x) :
    ∃ c : Cells D → K, (∃ g, c g ≠ 0) ∧ eligible B x (boardDir D c) := by
  rcases hx with ⟨z,rfl⟩ | ⟨i,u,rfl⟩
  · obtain ⟨c,hc,_⟩ := kernelDir D hb (fun _ _ ↦ (0 : K)) (by omega)
    exact ⟨c,hc,earlyEligible B z _⟩
  · obtain ⟨c,hc,h⟩ := kernelDir D hb (L i) (by omega)
    exact ⟨c,hc,highEligible B wf i u _ h⟩

def cut (D : At n b) (g : Cells D) : Poly K n →ₗ[K] Poly K n :=
  act (monomial (graph (deleted g)) 1)

theorem cutBoard [CharZero K] (D : At n b) (c : Cells D → K) (g : Cells D) (y : Poly K n)
    (hy : ∀ z, act z (target K n).val = 0 → act z y = 0) :
    cut D g (act (boardDir D c).val y) = c g • act (monomial (graph (forget D)) 1) y := by
  have h (i : Cells D) :
      cut D g (act (X (cell i)) y) =
      if g = i then act (monomial (graph (forget D)) 1) y else 0 := by
    rw [cut,← act_mul,X,monomial_mul_monomial,one_mul]
    split
    · rename_i heq
      subst i
      rw [← sub_eq_zero,← LinearMap.sub_apply,← map_sub]
      apply hy
      rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
      exact action_eq (refill g).1 (refill g).2
    · exact hy _ (action_zero (collision ‹g ≠ i›))
  simp only [boardDir,Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,h,smul_ite,smul_zero,Fintype.sum_ite_eq]

def cutSum (D : At n b) (R : Tuple L (n-(p+1)) →ₗ[K] Hom K n (n-(p+1))) :
    (Cells D → derivedSpace B) →ₗ[K] Poly K n :=
  ∑ g : Cells D, (cut D g).comp (((homogeneousSubmodule (Cell n) K (n-(p+1))).subtype.comp
    (R.domRestrict (derivedSpace B))).comp (LinearMap.proj g))

theorem cutMem (D : At n b) (R : Tuple L (n-(p+1)) →ₗ[K] Hom K n (n-(p+1)))
    (g : Cells D) (y : derivedSpace B) :
    cut D g (R y.val).val ∈ range (cutSum B D R) := by
  classical
  refine ⟨Pi.single g y,?_⟩
  rw [cutSum,LinearMap.sum_apply,Fintype.sum_eq_single g]
  · simp
  · intro i hi
    simp [Pi.single_eq_of_ne hi]


theorem coverBoard [CharZero K] (D : At n b) (hb : n < b^2) (wf : WitnessFamily B)
    (R : Tuple L (n-(p+1)) →ₗ[K] Hom K n (n-(p+1)))
    (hR : ∀ x, R (tuple a (p+1) (by omega) x) = targetRead a (p+1) (by omega) x) :
    range (matchDiff (Sdagger B wf) D) ≤ range (cutSum B D R) := by
  classical
  rw [matchDiff,range_domRestrict,Submodule.map_le_iff_le_comap,Sdagger]
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨c,⟨g,hg⟩,hc⟩ := generatorDir B D hb wf x hx
  let y := targetRead a p (by omega) x
  have hy (z : Poly K n) (hz : act z (target K n).val = 0) : act z y.val = 0 := by
    change act z (act (a.π p x).val (target K n).val) = 0
    rw [← act_mul,mul_comm,act_mul,hz,map_zero]
  let f := boardDir D c
  let t := B.actPack.μ₁ p (.inl rfl) f x
  have heq : (R (tuple a (p+1) (by omega) t)).val = act f.val y.val := by
    rw [hR]
    change act (a.π (p+1) (B.actPack.μ₁ p (.inl rfl) f x)).val (target K n).val =
      act f.val (act (a.π p x).val (target K n).val)
    rw [(B.actPack.one p _ f x).2,mulOp_val,mul_comm,act_mul]
  have hm := cutMem B D R g ⟨_,eligibleTuple B x f hc⟩
  change cut D g (R (tuple a (p+1) _ t)).val ∈ _ at hm
  rw [heq,cutBoard D c g y.val hy] at hm
  change act (monomial (graph (forget D)) 1) y.val ∈ range (cutSum B D R)
  exact (Submodule.smul_mem_iff _ hg).mp hm

theorem oneBoard [CharZero K] [Fintype ι] (wf : WitnessFamily B)
    (D : At n b) (hb : n < b^2) (hi : n < (n-p-1)^2) :
    finrank K (range (matchDiff (Sdagger B wf) D)) ≤
      b^2 * finrank K (J_phys K n n2) * n^2 * finrank K B.err := by
  obtain ⟨R,hR⟩ := B.recov (p+1) (by simp) (by omega)
  have h := (Submodule.finrank_mono (coverBoard B D hb wf R hR)).trans
    (finrank_range_le (cutSum B D R))
  let : Free K (derivedSpace B) := Free.of_basis (Basis.ofVectorSpace K ↥(derivedSpace B))
  rw [finrank_pi_fintype, sum_const,card_univ,smul_eq_mul] at h
  have hc : Fintype.card (Cells D) = b^2 := by simp [Cells,D.1.property,D.2.property,pow_two]
  rw [hc] at h
  exact (h.trans (Nat.mul_le_mul_left _ (derivedBound B hi))).trans_eq (by ring)


theorem daggerPolar [CharZero K] (wf : WitnessFamily B) :
    Sdagger B wf ≤ range (polarMap (target K n) (n-p) (Nat.sub_le _ _)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,_,rfl⟩
  apply (mem_board_iff n2 _ _).mpr
  intro Q hQ
  change act Q.val (act (a.π p x).val (target K n).val) = 0
  rw [← act_mul,mul_comm,act_mul,(mem_Ann _ n2 _).mp hQ,map_zero]

end PermExit1.F3
