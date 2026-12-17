module

public import PermExit1.F4Hit

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {p l : ℕ} (P : Parent K n)

theorem rank_top (hp : p ≤ n) (h : n.choose p ≤ Htrue P p hp) :
    Function.Surjective (phi P p hp) := by
  apply range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have he := Htrue_add_inner P p hp
  have hl := Submodule.finrank_le (Phi P p hp)
  rw [layer_finrank] at hl ⊢
  change finrank K (Phi P p hp) = _
  omega

theorem local_indep (hp : p ≤ n) (h : Function.Surjective (phi P p hp))
    (sz : p+l=n) (pos : 1 ≤ p) : IndependentUpTo P (l+1) := by
  classical
  intro S hs
  obtain ⟨R,hr,hc⟩ := exists_subset_card_eq (show p-1 ≤ Sᶜ.card by
    rw [card_compl,Fintype.card_fin];omega)
  let T : ↥(S : Set (Fin n)) → Sub (Fin n) p := fun i =>
    ⟨insert i.val R,by rw [card_insert_of_notMem (fun hm => (mem_compl.mp (hr hm)) i.property),hc];omega⟩
  have ht : Function.Injective T := by
    intro i j e
    have he : i.val ∈ (T j).val := by rw [← e]; exact mem_insert_self _ _
    exact Subtype.ext ((mem_insert.mp he).resolve_right fun hm => (mem_compl.mp (hr hm)) i.property)
  apply Fintype.linearIndependent_iff.mpr
  intro c he i
  obtain ⟨a,ha⟩ := h (Pi.single (T i) 1)
  have hh (j) : constantCoeff (act a.val ((linear K n (P j.val)).val * (subprod P R).val)) =
      if j = i then 1 else 0 := by
    have htj := congrFun ha (T j)
    simp only [phi_eval,Pi.single_apply,ht.eq_iff] at htj
    dsimp only [T] at htj
    rw [prod_insert (fun hm => (mem_compl.mp (hr hm)) j.property)] at htj
    exact htj
  have g := congrArg (fun x => constantCoeff (act a.val ((linear K n x).val *
      (subprod P R).val))) he
  simp only [map_sum,map_smul,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,sum_mul,smul_mul_assoc,constantCoeff_smul,hh,map_zero,
    ZeroMemClass.coe_zero,zero_mul] at g
  simpa using g

variable [CharZero K]

theorem act_slice (hp : p ≤ n) (a : Op K n p) :
    act a.val (term P).val = ∑ S : Sub (Fin n) p, phi P p hp a S • (subprod P S.valᶜ).val := by
  apply Board.tests_ext
  intro β
  rw [← act_mul,mul_comm,← show slotMap P (a.val * monomial β 1) univ =
    constantCoeff (act (a.val * monomial β 1) (term P).val) from rfl,
    slotMap_mul,← embed_phi P p hp]
  generalize phi P p hp a = x
  conv_lhs => rw [← (Pi.basisFun K _).sum_repr x]
  simp only [map_sum,map_smul,Pi.basisFun_apply,Pi.basisFun_repr,embed_single,
    LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,sqMul_unit_apply,subset_univ,ite_true,constantCoeff_smul]
  rfl

theorem single_slice (sz : p+l=n) (hp : p ≤ n) (A : Sub (Fin n) l)
    (a : Op K n p) (ha : phi P p hp a =
      Pi.single ⟨A.valᶜ,by rw [card_compl,Fintype.card_fin,A.property];omega⟩ 1) :
    act a.val (term P).val = (subprod P A.val).val := by
  rw [act_slice P hp,ha]
  simp [Pi.single_apply,ite_smul]
  exact congrArg (fun S => (subprod P S).val) (compl_compl _)

end PermExit1.F4_W
