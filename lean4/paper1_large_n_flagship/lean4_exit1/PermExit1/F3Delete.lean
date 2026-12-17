module

public import PermExit1.F3Pivots

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Board MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n j b k : ℕ}

def avoids (B : At n b) (T : At n k) :=
  Disjoint B.1.val T.1.val ∧ Disjoint B.2.val T.2.val

instance avoidsDec (B : At n b) (T : At n k) : Decidable (avoids B T) := by
  unfold avoids; infer_instance

theorem outside (hj : j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hj)) (B : At n b)
    (x : S) (T : At n k) (ht : ¬ avoids B T) :
    test (opposite (forget T)) (matchDiff S B x) = (0:K) := by
  let α := graph (opposite (opposite (forget T))) + graph (forget B)
  have ha : ¬ Good α := by
    intro h
    apply ht
    constructor
    · apply disjoint_left.mpr
      intro i h1 h2
      have e := h.1 i
      simp [α,rows_add,rows_graph,opposite,forget,h1,h2] at e
    · apply disjoint_left.mpr
      intro i h1 h2
      have e := h.2 i
      simp [α,cols_add,cols_graph,opposite,forget,h1,h2] at e
  change lcoeff K 0 (act (monomial _ 1) (act (monomial _ 1) x.val.val)) = 0
  obtain ⟨a,hx⟩ := hs x.property
  rw [← hx, polarMap_val,← act_mul,monomial_mul_monomial,one_mul,← act_mul,mul_comm,
    act_mul,action_zero ha,map_zero,map_zero]

theorem upperDelete (hj : j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hj))
    (T : Submodule K (Hom K n k)) (B : At n b)
    (I : Finset (At n k)) (hi : Function.Injective (evalAt (boardEval T) I))
    (close : ∀ x : S, ∃ y : T, y.val.val = matchDiff S B x) :
    finrank K (range (matchDiff S B)) ≤ (I.filter (avoids B)).card := by
  let f : range (matchDiff S B) →ₗ[K] (↥(I.filter (avoids B)) → K) :=
    LinearMap.pi fun t ↦ (test (opposite (forget t.val))).domRestrict _
  have hf : Function.Injective f := by
    rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩ e
    obtain ⟨a,ha⟩ := close x
    obtain ⟨c,hc⟩ := close y
    have eq : a = c := by
      apply hi
      funext t
      change test (opposite (forget t.val)) a.val.val = test (opposite (forget t.val)) c.val.val
      rw [ha,hc]
      by_cases h : avoids B t.val
      · exact congrFun e ⟨t.val,mem_filter.mpr ⟨t.property,h⟩⟩
      · rw [outside hj S hs B x t.val h,outside hj S hs B y t.val h]
    exact Subtype.ext (ha.symm.trans (eq ▸ hc))
  have h := finrank_le_finrank_of_injective hf
  rwa [finrank_pi,Fintype.card_coe] at h

theorem deleteBoards (hj : j ≤ n) (hk : k ≤ n) (hb : b ≤ j)
    (S : Submodule K (Hom K n j)) (T : Submodule K (Hom K n k))
    (hs : S ≤ range (polarMap (target K n) j hj)) (ht : T ≤ range (polarMap (target K n) k hk))
    (close : ∀ B : At n b, ∀ x : S, ∃ y : T, y.val.val = matchDiff S B x) :
    finrank K S * (j.choose b)^2 ≤ finrank K T * ((n-k).choose b)^2 := by
  obtain ⟨I,hi,hin,_⟩ := boardPivots hk T ht
  refine (boardAverage ⟨hb,hj⟩ S hs).trans ((sum_le_sum fun B _ ↦
    upperDelete hj S hs T B I hin (close B)).trans_eq ?_)
  simp only [card_filter]
  rw [sum_comm]
  have e (A : At n k) : (∑ B : At n b, if avoids B A then 1 else 0) =
      ((n-k).choose b)^2 := by
    rw [← card_filter, ← countBoards b (complement hk A.1,complement hk A.2)]
    congr 1
    ext B
    rw [mem_filter,mem_filter]
    simp only [avoids,below,complement,Equiv.coe_fn_mk,subset_compl_iff_disjoint_right]
  simp_rw [e]
  rw [sum_const,smul_eq_mul,hi]

def contactSpace {ι : Type*} (L : ι → Parent K n) (E : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  (⨆ i ∈ E,range (polarMap (term (L i)) j hj)) ⊓ range (polarMap (target K n) j hj)

theorem deleteStep (hj : 1 ≤ j ∧ j ≤ n)
    (S : Submodule K (Hom K n j)) (T : Submodule K (Hom K n (j-1)))
    (hs : S ≤ range (polarMap (target K n) j hj.2))
    (ht : T ≤ range (polarMap (target K n) (j-1) (by omega)))
    (close : ∀ g : Cell n, ∀ x : S, ∃ y : T, y.val.val = pderiv g x.val.val) :
    j^2 * finrank K S ≤ (n-j+1)^2 * finrank K T := by
  have h (B : At n 1) (x : S) :
      ∃ y : T, y.val.val = matchDiff _ B x := by
    obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card ↥(forget B).val.1 = 1 from
      (Fintype.card_coe _).trans B.1.property)
    let g : Cell n := (i.val,(equivOfCardEq (forget B).property i).val)
    have e : graph (forget B) = Finsupp.single g 1 := by
      unfold Board.graph
      rw [sum_eq_single i]
      · exact fun y _ h ↦ (h (hi y)).elim
      · simp
    change ∃ y : T, y.val.val = act (monomial (graph (forget B)) 1) x.val.val
    rw [e]
    obtain ⟨y,hy⟩ := close g x
    rw [← act_X] at hy
    exact ⟨y,hy⟩
  have hh := deleteBoards hj.2 (by omega : j-1 ≤ n) hj.1 _ _ hs ht h
  rw [Nat.choose_one_right,Nat.choose_one_right,show (n-(j-1))^2=(n-j+1)^2 by congr 1;omega,mul_comm (finrank K S) (j^2),mul_comm (finrank K T) ((n-j+1)^2)] at hh
  exact hh

theorem ordinaryContactDelete {ι : Type*} (L : ι → Parent K n) (E : Finset ι)
    (hj : 1 ≤ j ∧ j ≤ n)
    (close : ∀ g : Cell n, ∀ x : contactSpace L E j hj.2,
      ∃ y : contactSpace L E (j-1) (by omega), y.val.val = pderiv g x.val.val) :
    j^2 * finrank K (contactSpace L E j hj.2) ≤
      (n-j+1)^2 * finrank K (contactSpace L E (j-1) (by omega)) := by
  exact deleteStep hj _ _ inf_le_right inf_le_right close

variable {ι : Type*} {L : ι → Parent K n} {n2 : 2 ≤ n} (a : EvalFamily L n2)

def pullPolar (j : ℕ) : Hom K n j →ₗ[K] Dual K (a.columns j) :=
  (a.π j).dualMap.comp (polarPair K n j).toLinearMap

def liftedContact (E : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  (range (readings a E j hj).dualMap).comap (pullPolar a j) ⊓
  range (polarMap (target K n) j hj)

theorem pullTarget (hj : j ≤ n) :
    (range (polarMap (target K n) j hj)).map (pullPolar a j) =
      range (targetRead a j hj).dualMap := by
  rw [pullPolar,Submodule.map_comp,polar_single,targetRead,← dualMap_comp_dualMap,
    range_comp,range_dualMap_eq_dualAnnihilator_ker]
  rfl

theorem contactImage (E : Finset ι) (hj : j ≤ n) :
    (liftedContact a E j hj).map (pullPolar a j) =
      range (readings a E j hj).dualMap ⊓ range (targetRead a j hj).dualMap := by
  rw [← pullTarget]
  ext y
  constructor
  · rintro ⟨x,⟨hx,hy⟩,rfl⟩
    exact ⟨hx,x,hy,rfl⟩
  · rintro ⟨hy,x,hx,rfl⟩
    exact ⟨x,⟨hy,hx⟩,rfl⟩

/-- Only the lower target board must retain independent columns. -/
theorem contactDelete (E : Finset ι) (hj : 1 ≤ j ∧ j ≤ n)
    (_valid : a.valid (j-1) ∧ a.valid j)
    (close : ∀ g : Cell n, ∀ x : liftedContact a E j hj.2,
      ∃ y : liftedContact a E (j-1) (by omega), y.val.val = pderiv g x.val.val)
    (boards : Function.Injective ((pullPolar a (j-1)).domRestrict
      (range (polarMap (target K n) (j-1) (by omega))))) :
    j^2 * contact (readings a E j hj.2) (targetRead a j hj.2) ≤
      (n-j+1)^2 * contact (readings a E (j-1) (by omega)) (targetRead a (j-1) (by omega)) := by
  let S := liftedContact a E j hj.2
  let T := liftedContact a E (j-1) (by omega)
  have hi : Function.Injective ((pullPolar a (j-1)).domRestrict T) := by
    intro x y ex
    have e := @boards ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩ ex
    have eq := congrArg Subtype.val e
    exact Subtype.ext eq
  have ht := finrank_range_of_inj hi
  rw [range_domRestrict] at ht
  rw [contact,contact,← contactImage,← contactImage,ht]
  exact (Nat.mul_le_mul_left _ (Submodule.finrank_map_le _ S)).trans
    (deleteStep hj S T inf_le_right inf_le_right close)

end PermExit1.F3
