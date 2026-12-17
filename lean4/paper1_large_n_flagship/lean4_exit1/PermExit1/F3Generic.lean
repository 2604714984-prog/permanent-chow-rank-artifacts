module

public import PermExit1.F3Down

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Matrix

variable {K : Type*} [Field K] {m s q : ℕ}

theorem moments [CharZero K] {I : Type*} [Fintype I] (x : I → Fin q → K)
    (c : I → K) (h : ∀ β : Aux q s, ∑ i, c i * divided (x i) β = 0)
    (l : Matrix (Fin m) (Fin q) K) (U : Finset (Fin m)) {d : ℕ}
    (β : Aux q d) (hd : d+U.card = s) :
    ∑ i, c i * divided (x i) β * ∏ j ∈ U, (l *ᵥ x i) j = 0 := by
  induction U using Finset.induction_on generalizing d with
  | empty =>
    simp at hd
    subst s
    simpa using h β
  | @insert j U hj ih =>
    rw [card_insert_of_notMem hj] at hd
    let w (i : I) := ∏ k ∈ U, (l *ᵥ x i) k
    have hp (a : Fin q) : ∑ i, c i * divided (x i) β * (l j a * x i a * w i) = 0 := by
      have he := ih (Sym.cons a β) (by omega)
      let r := (((Sym.cons a β).val.count a : ℕ) : K)
      refine Eq.trans ?_ (show l j a * r * (∑ i, c i * divided (x i) (Sym.cons a β) * w i) = 0
        by rw [show (∑ i, c i * divided (x i) (Sym.cons a β) * w i) = 0 from he,mul_zero])
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      calc
        _ = l j a * (c i * w i) * (x i a * divided (x i) β) := by ring
        _ = _ := by rw [← divided_cons];unfold r;ring
    have hh := sum_eq_zero (s := univ) (fun a _ ↦ hp a)
    rw [sum_comm] at hh
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro i _
    rw [prod_insert hj,Matrix.mulVec,dotProduct,sum_mul,mul_sum]

abbrev Nodes (T : Sub (Fin m) (s+1)) := ↥(T.valᶜ.powersetCard s)

theorem interpolation [CharZero K] (hq : 0 < q) (hm : m = 2*s+q)
    (T : Sub (Fin m) (s+1)) (l : Matrix (Fin m) (Fin q) K)
    (x : Nodes T → Fin q → K) (hx : ∀ U i, (l *ᵥ x U) i = 0 ↔ i ∈ T.valᶜ \ U.val) :
    Submodule.span K (Set.range (fun U : Nodes T ↦ (divided (x U) : Aux q s → K))) = ⊤ := by
  have e : Fintype.card (Nodes T) = (q+s-1).choose s := by
    unfold Nodes
    rw [Fintype.card_coe,card_powersetCard,card_compl,Fintype.card_fin,T.property,
      show m-(s+1) = q+s-1 by omega]
  let : Nonempty (Nodes T) := Fintype.card_pos_iff.mp (e.symm ▸ Nat.choose_pos (by omega))
  apply LinearIndependent.span_eq_top_of_card_eq_finrank
  · rw [Fintype.linearIndependent_iff]
    intro c hc U
    have h (β : Aux q s) : ∑ i, c i * divided (x i) β = 0 := by
      simpa [Finset.sum_apply] using congrFun hc β
    have hu := mem_powersetCard.mp U.property
    let z : Aux q 0 := ⟨0,rfl⟩
    have hz (i : Nodes T) : divided (x i) z = 1 := by simp [divided,invFact,z]
    have ha := moments x c h l U.val z (by rw [hu.2,zero_add])
    rw [Fintype.sum_eq_single U,hz,mul_one] at ha
    · apply (mul_eq_zero.mp ha).resolve_right
      exact prod_ne_zero_iff.mpr fun j hj ↦ by simp [hx,hj]
    · intro V hv
      have hn : ¬ U.val ⊆ V.val := fun h ↦ hv (Subtype.ext
        (eq_of_subset_of_card_le h (by rw [hu.2,(mem_powersetCard.mp V.property).2])).symm)
      obtain ⟨j,hj,hnj⟩ := not_subset.mp hn
      rw [prod_eq_zero hj ((hx V j).mpr (mem_sdiff.mpr ⟨hu.1 hj,hnj⟩)),mul_zero]
  · unfold Aux
    rw [e,finrank_pi,Sym.card_sym_eq_choose,Fintype.card_fin]


theorem injectAdjLeft [CharZero K] (hq : 0 < q) (hm : m = 2*s+q)
    (l : Matrix (Fin m) (Fin q) K)
    (h : ∀ A : Sub (Fin m) q, (subsetRows A l).det ≠ 0)
    (f : Row m s q → K) (hf : f ᵥ* Adj s l = 0) : f = 0 := by
  funext t
  obtain ⟨T,β⟩ := t
  have hc (U : Nodes T) : (T.valᶜ \ U.val).card + 1 = q := by
    obtain ⟨hs,hu⟩ := mem_powersetCard.mp U.property
    rw [card_sdiff_of_subset hs,hu,card_compl,Fintype.card_fin,T.property]
    omega
  choose x hx using fun U ↦ removeRows l h _ (hc U)
  let g : (Aux q s → K) →ₗ[K] K :=
    ∑ γ : Aux q s, f (T,γ) • LinearMap.proj γ
  have hg : Submodule.span K (Set.range (fun U : Nodes T ↦
      (divided (x U) : Aux q s → K))) ≤ ker g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,rfl⟩
    obtain ⟨hs,hu⟩ := mem_powersetCard.mp U.property
    apply mem_ker.mpr
    simpa [g,LinearMap.sum_apply,evalDiv] using vanishedPoint l f hf T U.val hu hs (x U) (hx U)
  rw [interpolation hq hm T l x hx] at hg
  have hh := mem_ker.mp (hg (Submodule.mem_top (x := (Pi.single β 1 : Aux q s → K))))
  simpa [g,LinearMap.sum_apply,Pi.single_apply] using hh

def adjEnum (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) : Row m s q ≃ Col m s q :=
  Fintype.equivOfCardEq (adjSize m s q hq hm).1

def squareAdj {K : Type*} [CommRing K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) (l : Matrix (Fin m) (Fin q) K) :=
  (Adj s l).submatrix _root_.id (adjEnum hq hm)

theorem adj_generic [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q)
    (l : Matrix (Fin m) (Fin q) K)
    (h : ∀ A : Sub (Fin m) q, (subsetRows A l).det ≠ 0) :
    (squareAdj hq hm l).det ≠ 0 := by
  intro hz
  obtain ⟨f,hne,hf⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hz
  apply hne
  apply injectAdjLeft hq.1 hm l h
  funext a
  obtain ⟨t,rfl⟩ := (adjEnum hq hm).surjective a
  exact congrFun hf t

end PermExit1.F3
