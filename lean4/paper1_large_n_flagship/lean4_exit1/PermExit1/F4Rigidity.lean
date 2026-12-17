module

public import PermExit1.F4Isolate

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_W
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable {P : Parent K n}

def Delta (P : Parent K n) (A : Finset (Fin n)) (u : Fin n → Op K n 1) :=
  ∀ S ⊆ A, ∀ t ∈ A, act (u t).val (subprod P S).val =
    if t ∈ S then (subprod P (S.erase t)).val else 0

theorem exists_delta (A : Finset (Fin n)) (h : LinearIndepOn K P (↑A)) :
    ∃ u, Delta P A u := by
  classical
  have aux (t : Fin n) : ∃ c : Cell n → K, ∀ k ∈ A,
      (∑ g, c g * P k g) = if k = t then 1 else 0 := by
    by_cases ht : t ∈ A
    · let v : ↥(A : Set (Fin n)) → Cell n → K := fun i => P i
      have li : LinearIndependent K v := h
      let j : ↥(A : Set (Fin n)) := ⟨t,ht⟩
      obtain ⟨f,hf⟩ := ((Finsupp.lapply j).comp li.repr).exists_extend
      refine ⟨fun g => f (Pi.basisFun K (Cell n) g),fun k hk => ?_⟩
      let i : ↥(A : Set (Fin n)) := ⟨k,hk⟩
      have e := LinearMap.congr_fun hf (⟨v i,Submodule.subset_span ⟨i,rfl⟩⟩ :
        Submodule.span K (Set.range v))
      rw [comp_apply,comp_apply,li.repr_eq_single i _ rfl] at e
      have he := congrArg f ((Pi.basisFun K (Cell n)).sum_repr (P k))
      simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at he
      simpa [Finsupp.single_apply,i,j,eq_comm,mul_comm] using he.trans e
    · exact ⟨0,fun k hk => by simp [show k ≠ t from fun he => ht (he ▸ hk)]⟩
  choose c hc using aux
  refine ⟨fun t => firstSymbol (c t),fun S hs t _ => ?_⟩
  change act (linear K n (c t)).val _ = _
  simp only [linear_apply,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    act_X,subprod_derivative,smul_sum,smul_smul]
  rw [sum_comm]
  have he (k) (hk : k ∈ S) : (∑ g, (c t g * P k g) • (subprod P (S.erase k)).val) =
      (if k = t then (subprod P (S.erase k)).val else 0) := by
    rw [← sum_smul,hc t k (hs hk)];simp [ite_smul]
  rw [sum_congr rfl he];simp

theorem subprod_ne (nz : ∀ t, P t ≠ 0) (S : Finset (Fin n)) :
    (subprod P S).val ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _ h
  exact nz i ((linear K n).map_eq_zero_iff.mp (Subtype.ext h))

theorem commute (a b f : Poly K n) : act a (act b f) = act b (act a f) := by
  rw [← act_mul,← act_mul,mul_comm]

variable [CharZero K]
theorem rigid (nz : ∀ t, P t ≠ 0) (S : Finset (Fin n)) (u : Fin n → Op K n 1)
    (hu : Delta P S u) (f : Poly K n) (hf : f.IsHomogeneous S.card)
    (hd : ∀ g, act (X g) f = ∑ t ∈ S, P t g • act (u t).val f)
    (sq : ∀ t ∈ S, act (u t).val (act (u t).val f) = 0) :
    ∃ c : K, f = c • (subprod P S).val := by
  classical
  by_cases hs : S = ∅
  · subst S
    change f ∈ homogeneousSubmodule (Cell n) K (∅ : Finset (Fin n)).card at hf
    rw [card_empty,homogeneousSubmodule_zero,Submodule.mem_one] at hf
    obtain ⟨c,hc⟩ := hf
    exact ⟨c,hc.symm.trans (by simp [subprod,smul_eq_C_mul])⟩
  have ih (t) (ht : t ∈ S) : ∃ c : K, act (u t).val f = c • (subprod P (S.erase t)).val := by
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    apply rigid nz (S.erase t) u
      (fun A hA i hi => hu A (hA.trans (erase_subset _ _)) i (mem_of_mem_erase hi))
    · rw [card_erase_of_mem ht]
      exact act_homogeneous hpos (u t) (⟨f,hf⟩ : Hom K n S.card)
    · intro g
      rw [commute,hd,map_sum]
      rw [← add_sum_erase _ _ ht,map_smul,sq t ht,smul_zero,zero_add]
      exact sum_congr rfl fun i _ => by rw [map_smul,commute]
    · intro i hi
      rw [commute (u i).val (u t).val,commute (u i).val (u t).val,
        sq i (mem_of_mem_erase hi),map_zero]
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr hs
  obtain ⟨c,hc⟩ := ih t ht
  have one (i) (hi : i ∈ S) : act (u i).val f = c • (subprod P (S.erase i)).val := by
    by_cases ne : i = t
    · subst i; exact hc
    obtain ⟨b,hb⟩ := ih i hi
    have e := commute (u i).val (u t).val f
    rw [hc,hb,map_smul,map_smul,hu _ (erase_subset _ _) i hi,hu _ (erase_subset _ _) t ht,
      ite_eq_left (mem_erase.mpr ⟨ne,hi⟩),ite_eq_left (mem_erase.mpr ⟨Ne.symm ne,ht⟩),
      erase_right_comm] at e
    exact hb.trans (congrArg (fun d => d • (subprod P (S.erase i)).val)
      (smul_left_injective K (subprod_ne nz _) e.symm))
  refine ⟨c,?_⟩
  have eq (g) : pderiv g f = c • pderiv g (subprod P S).val := by
    rw [← act_X,hd,subprod_derivative,smul_sum]
    exact sum_congr rfl fun i hi => by rw [one i hi,smul_comm]
  have he := euler (⟨f,hf⟩ : Hom K n S.card)
  change ∑ g, X g * pderiv g f = (S.card : K) • f at he
  simp_rw [eq,mul_smul_comm,← smul_sum,euler,smul_comm c] at he
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨t,ht⟩) : (S.card : K) ≠ 0) he.symm
termination_by S.card
decreasing_by exact card_erase_lt_of_mem ht

end PermExit1.F4_W
