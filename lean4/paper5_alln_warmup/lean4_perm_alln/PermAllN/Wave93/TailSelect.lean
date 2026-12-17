module
public import PermAllN.Wave93.Prefix

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def projDim (U : Submodule K (I → V)) (S : Finset I) := finrank K (U.map (project S))
def increment (U : Submodule K (I → V)) (S : Finset I) (i : I) := finrank K (slice U S i)

theorem add_coord (U : Submodule K (I → V)) (S : Finset I) (i : I) :
    projDim U (insert i S) = projDim U S + increment U S i := by
  have := split_prefix S U
  have := split_prefix (insert i S) U
  have := split_slice U S i
  unfold projDim increment
  omega

omit [Fintype I] [DecidableEq I] in
theorem increment_anti (U : Submodule K (I → V)) {S T : Finset I} (h : S ⊆ T) (i : I) :
    increment U T i ≤ increment U S i :=
  Submodule.finrank_mono (Submodule.map_mono (show killed U T ≤ killed U S from
    fun _ hx => ⟨hx.1,fun k hk => hx.2 k (h hk)⟩))

theorem marginal_sum (U : Submodule K (I → V)) (T : Finset I) :
    ∑ i ∈ T, increment U (T.erase i) i ≤ projDim U T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,erase_insert ha,add_coord,add_comm (projDim _ _)]
    refine Nat.add_le_add_left ((sum_le_sum ?_).trans ih) _
    intro i _
    exact increment_anti U (erase_subset_erase _ (subset_insert a S)) _

theorem select_r (U : Submodule K (I → V)) (T : Finset I) (r : ℕ) (hr : r ≤ T.card) :
    ∃ Q ⊆ T, Q.card = r ∧ r * projDim U T ≤ T.card * projDim U Q := by
  induction m : T.card using Nat.strong_induction_on generalizing T with
  | ind m ih =>
    by_cases he : r = T.card
    · exact ⟨T,Subset.rfl,he.symm,by rw [he,m]⟩
    have hp : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨i,hi,hi'⟩ := exists_min_image T (fun k => increment U (T.erase k) k) hp
    let S := T.erase i
    have hs : S.card + 1 = T.card := card_erase_add_one hi
    obtain ⟨Q,hq,hc,hb⟩ := ih S.card (by omega) S (by omega) rfl
    refine ⟨Q,hq.trans (erase_subset _ _),hc,?_⟩
    have d : T.card * increment U S i ≤ projDim U T := by
      have e := (sum_le_sum hi').trans (marginal_sum U T)
      simpa only [sum_const,smul_eq_mul] using e
    have e : projDim U T = projDim U S + increment U S i := by
      have a := add_coord U (T.erase i) i
      rw [insert_erase hi] at a
      exact a
    have f : S.card * increment U S i ≤ projDim U S := by
      rw [← hs,add_mul,one_mul,e] at d
      omega
    rw [e,← m,← hs,add_mul,mul_add,one_mul]
    apply Nat.add_le_add hb
    by_cases h : S.card = 0
    · rw [show r = 0 by omega,zero_mul]; exact Nat.zero_le _
    apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero h)
    rw [mul_left_comm]
    exact (Nat.mul_le_mul_left _ f).trans hb

end PermAllN.Wave93
