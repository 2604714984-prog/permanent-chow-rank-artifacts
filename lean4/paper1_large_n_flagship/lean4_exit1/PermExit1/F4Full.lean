module

public import PermExit1.F4Core

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem slot_dual {P : Parent K n} (h : LinearIndependent K P) (t : Fin n) :
    ∃ c : Cell n → K, ∀ k, (∑ g, c g * P k g) = if k = t then 1 else 0 := by
  obtain ⟨f,hf⟩ := ((Finsupp.lapply t).comp h.repr).exists_extend
  refine ⟨fun g => f (Pi.basisFun K (Cell n) g),fun k => ?_⟩
  have e := LinearMap.congr_fun hf
    (⟨P k,Submodule.subset_span ⟨k,rfl⟩⟩ : Submodule.span K (Set.range P))
  simp at e
  rw [h.repr_eq_single k _ rfl,Finsupp.single_apply] at e
  have he := congrArg f ((Pi.basisFun K (Cell n)).sum_repr (P k))
  simp only [map_sum,map_smul,smul_eq_mul,Pi.basisFun_repr] at he
  simpa [mul_comm] using he.trans e

theorem slot_letter {P : Parent K n} (h : LinearIndependent K P) (t : Fin n) :
    ∃ a : Op K n 1, slotMap P a.val = unit K {t} := by
  obtain ⟨c,hc⟩ := slot_dual h t
  refine ⟨firstSymbol c,funext fun S => ?_⟩
  by_cases hs : S.card = 1
  · obtain ⟨k,rfl⟩ := card_eq_one.mp hs
    change slotMap P (linear K n c).val {k} = _
    simp [linear_apply,slotMap_X,hc,unit]
  · rw [slotMap_support P (firstSymbol c) S hs]
    simp [unit,show S ≠ {t} from fun he => hs (by simp [he])]

theorem slot_word {P : Parent K n} (h : LinearIndependent K P) (S : Finset (Fin n)) :
    ∃ a : Op K n S.card, slotMap P a.val = unit K S := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨1,isHomogeneous_one _ _⟩,slotMap_one _⟩
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht]
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := slot_letter h t
    refine ⟨mulOp a b,?_⟩
    simp [mulOp_val,slotMap_mul,ha,hb,sqMul_basis,mulBasis,ht]

theorem embed_single {j : ℕ} (S : Sub (Fin n) j) :
    embedLayer (Pi.single S (1 : K)) = unit K S.val := by
  funext U
  by_cases hu : U.card = j
  · simp [embedLayer_apply,hu,unit,Pi.single_apply,Subtype.ext_iff]
  · simp [embedLayer_ne _ _ hu,unit,show U ≠ S.val from fun h => hu (h ▸ S.property)]

theorem full_phi {P : Parent K n} (h : LinearIndependent K P) (j : ℕ) (hj : j ≤ n) :
    Phi P j hj = ⊤ := by
  apply top_unique
  intro x _
  have hm (S : Sub (Fin n) j) : Pi.basisFun K _ S ∈ Phi P j hj := by
    rw [Pi.basisFun_apply]
    obtain ⟨S,rfl⟩ := S
    obtain ⟨a,ha⟩ := slot_word h S
    exact ⟨a,embedLayer_injective (by rw [embed_phi,ha,embed_single])⟩
  rw [← (Pi.basisFun K (Sub (Fin n) j)).sum_repr x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hm i)

theorem no_rad {P : Parent K n} (h : LinearIndependent K P) (j : ℕ) (hj : j ≤ n) :
    inner P j hj = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  have he := (mem_outer P j hj u).mp hu.2
  change u = 0
  funext S
  rw [← top_single hj u S]
  exact he ⟨_,by rw [full_phi h]; trivial⟩

theorem full_rank {P : Parent K n} (h : LinearIndependent K P) (j : ℕ) (hj : j ≤ n) :
    Htrue P j hj = n.choose j := by
  have he := Htrue_add_inner P j hj
  rwa [no_rad h,finrank_bot,add_zero,full_phi h,finrank_top,layer_finrank] at he

theorem full_read {P : Parent K n} (hn : 2 ≤ n) (h : FullAt P hn) :
    (IP K n 2 hn).map (read P 2 hn) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨a,rfl⟩ := read_surj P _ _ y
  obtain ⟨q,hq,he⟩ := (show phi P 2 hn a ∈ J_i P hn by rw [h.2]; trivial)
  exact ⟨q,hq,congrArg (inRad P 2 hn).mkQ (Subtype.ext he)⟩

end PermExit1.F4_0
