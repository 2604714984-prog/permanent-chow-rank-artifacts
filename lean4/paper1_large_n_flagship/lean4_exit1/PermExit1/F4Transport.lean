module

public import PermExit1.F4Low

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
variable [Fintype ι] [CharZero K] {w : ι → K} {L : ι → Parent K n} {n3 : 3 ≤ n}
  {D H B : Finset ι} {i k : ι} (ord : WOrder w L n3 D H B)

theorem low_one (hk : k ∈ B) {A : Sub (Fin n) ord.sizes.l} {a} (ha : Isolator ord i A a)
    (b : Op K n 1) (hz : act b.val (subprod (L i) A.val).val = 0) :
    act b.val (act a.val (term (L k)).val) = 0 := by
  have := ord.sizes.step
  have := ord.sizes.hn
  rw [← act_mul,mul_comm]
  apply low_pass ord (by omega) (.inr (by omega)) hk (mulOp a b)
    (joint_mul _ _ _ (show a ∈ Joint L (rest D H i) _ _ from ha.1))
  rw [mulOp_val,mul_comm,act_mul,ha.2,hz]

theorem scale_slice (hi : i ∈ H) (hk : k ∈ B) {A : Sub (Fin n) ord.sizes.l}
    {a} (ha : Isolator ord i A a) : ∃ c : K, act a.val (term (L k)).val =
    c • (subprod (L i) A.val).val := by
  have step := ord.sizes.step
  have hn := ord.sizes.hn
  have dual := ord.sizes.dual
  obtain ⟨u,hu⟩ := exists_delta A.val ((W.isolate ord hi).1 _ (by rw [A.property];omega))
  apply rigid ((nonzeroProduct _).mp (ord.nz i).2) A.val u hu
  · have he := act_homogeneous ord.sizes.pn a (term (L k))
    rwa [show n-ord.sizes.p = A.val.card by rw [A.property];omega] at he
  · intro g
    let b := cellOp K g - ∑ t ∈ A.val, L i t g • u t
    have hb (f : Poly K n) : act b.val f = 0 ↔ act (X g) f =
        ∑ t ∈ A.val, L i t g • act (u t).val f := by
      simp only [b,Submodule.coe_sub,Submodule.coe_sum,Submodule.coe_smul_of_tower,cellOp,
        map_sub,map_smul,map_sum,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.sum_apply,
        sub_eq_zero]
    apply (hb _).mp
    apply low_one ord hk ha b
    rw [hb,act_X,subprod_derivative]
    exact sum_congr rfl fun t ht => by rw [hu _ (Subset.refl _) t ht,ite_eq_left ht]
  · intro t ht
    let b := mulOp (u t) (u t)
    have he (f : Poly K n) : act (mulOp a b).val f =
        act (u t).val (act (u t).val (act a.val f)) := by
      rw [mulOp_val,mul_comm,act_mul];exact act_mul ..
    rw [← he]
    apply low_pass ord (by omega) (.inl step) hk _ (joint_mul _ a b
      (show a ∈ Joint L (rest D H i) _ _ from ha.1))
    rw [he,ha.2,hu _ (Subset.refl _) t ht,ite_eq_left ht,hu _ (erase_subset _ _) t ht,
      ite_eq_right (notMem_erase _ _)]

theorem compare_slices (hi : i ∈ H) (hk : k ∈ B)
    {A C : Sub (Fin n) ord.sizes.l} {a b} (ha : Isolator ord i A a) (hb : Isolator ord i C b)
    {r s : K} (hr : act a.val (term (L k)).val = r • (subprod (L i) A.val).val)
    (hs : act b.val (term (L k)).val = s • (subprod (L i) C.val).val)
    (t v : Fin n) (ht : t ∈ A.val) (hv : v ∈ C.val) (eq : A.val.erase t = C.val.erase v) :
    r = s := by
  obtain ⟨u,hu⟩ := exists_delta A.val ((W.isolate ord hi).1 _ (by rw [A.property];omega))
  obtain ⟨z,hz⟩ := exists_delta C.val ((W.isolate ord hi).1 _ (by rw [C.property];omega))
  have step := ord.sizes.step
  have hn := ord.sizes.hn
  let q := mulOp a (u t) - mulOp b (z v)
  have hq (f : Poly K n) : act q.val f = 0 ↔
      act (u t).val (act a.val f) = act (z v).val (act b.val f) := by
    rw [show q = mulOp a (u t) - mulOp b (z v) from rfl,Submodule.coe_sub,map_sub,
      LinearMap.sub_apply,sub_eq_zero,mulOp_val,mulOp_val,mul_comm a.val,mul_comm b.val,
      act_mul,act_mul]
  have joint : q ∈ Joint L (rest D H i) (ord.sizes.p+1) (by omega) :=
    Submodule.sub_mem _ (joint_mul _ a _ ha.1) (joint_mul _ b _ hb.1)
  have hf : act q.val (term (L i)).val = 0 := by
    rw [hq,ha.2,hb.2,hu _ (Subset.refl _) t ht,hz _ (Subset.refl _) v hv,ite_eq_left ht,
      ite_eq_left hv,eq]
  have he := (hq _).mp (low_pass ord _ (.inr step) hk q joint hf)
  rw [hr,hs,map_smul,map_smul,hu _ (Subset.refl _) t ht,hz _ (Subset.refl _) v hv,
    ite_eq_left ht,ite_eq_left hv,eq] at he
  exact smul_left_injective K (subprod_ne ((nonzeroProduct _).mp (ord.nz i).2) _) he

omit [CharZero K] [Fintype ι] in
theorem exchange {l : ℕ} {α : Type*} (f : Sub (Fin n) l → α)
    (step : ∀ A C : Sub (Fin n) l, ∀ t ∈ A.val, ∀ v ∈ C.val, A.val.erase t = C.val.erase v → f A = f C)
    (A C : Sub (Fin n) l) : f A = f C := by
  by_cases ne : A = C
  · rw [ne]
  obtain ⟨t,ht,hnt⟩ := not_subset.mp (show ¬ A.val ⊆ C.val from fun hs =>
    ne (Subtype.ext (eq_of_subset_of_card_le hs (by rw [A.property,C.property]))))
  obtain ⟨v,hv,hnv⟩ := not_subset.mp (show ¬ C.val ⊆ A.val from fun hs =>
    ne (Subtype.ext (eq_of_subset_of_card_le hs (by rw [A.property,C.property])).symm))
  have hm : v ∉ A.val.erase t := fun h => hnv (mem_of_mem_erase h)
  let B : Sub (Fin n) l := ⟨insert v (A.val.erase t),by
    rw [card_insert_of_notMem hm,card_erase_add_one ht,A.property]⟩
  have lt : (B.val \ C.val).card < (A.val \ C.val).card := by
    apply card_lt_card
    constructor
    · intro i hi
      obtain ⟨hi,hc⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨mem_of_mem_erase ((mem_insert.mp hi).resolve_left fun h =>
        hc (h.symm ▸ hv)),hc⟩
    · intro sub
      have he := (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨ht,hnt⟩))).1
      exact notMem_erase _ _ ((mem_insert.mp he).resolve_left fun h => hnt (h.symm ▸ hv))
  exact (step A B t ht v (mem_insert_self _ _) (erase_insert hm).symm).trans
    (exchange f step B C)
termination_by (A.val \ C.val).card

theorem W.transport (hi : i ∈ H) (hk : k ∈ B) :
    Joint L (front D H) ord.sizes.h ord.sizes.hn ≤ IF L B ord.sizes.h ord.sizes.hn ∧
    ∃ r : K, ∀ A : Sub (Fin n) ord.sizes.l, ∀ a, Isolator ord i A a →
      act a.val (term (L k)).val = r • act a.val (term (L i)).val := by
  classical
  choose b hb using (W.isolate ord hi).2
  choose f hf using fun A => scale_slice ord hi hk (hb A)
  obtain ⟨S,_,hs⟩ := exists_subset_card_eq (show ord.sizes.l ≤ (univ : Finset (Fin n)).card by
    rw [card_univ,Fintype.card_fin];have := ord.sizes.dual;omega)
  let U : Sub (Fin n) ord.sizes.l := ⟨S,hs⟩
  have he (A C) := exchange f (fun A C t ht v hv eq =>
    compare_slices ord hi hk (hb A) (hb C) (hf A) (hf C) t v ht hv eq) A C
  refine ⟨low_h ord,f U,fun A a ha => ?_⟩
  obtain ⟨c,hc⟩ := scale_slice ord hi hk ha
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < A.val.card by rw [A.property];have := ord.sizes.l2;omega)
  have eq := compare_slices ord hi hk ha (hb A) hc (hf A) t t ht ht rfl
  rw [hc,ha.2,eq,he A U]

end PermExit1.F4_W
