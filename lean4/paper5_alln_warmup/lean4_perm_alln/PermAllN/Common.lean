module
public import PermAllN.Initial

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Filter
variable {K I : Type*} [Field K] {n : ℕ}

theorem common_on [CharZero K] (L : I → Parent K n) (hl : ∀ a i, L a i ≠ 0)
    (s : Finset I) :
    ∃ A : Coeff K n, Valid A ∧ ∀ a ∈ s, Good (slotMap (L a) (phys A).val) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [Valid],by simp⟩
  | @insert a s _ ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨C,hC,hc⟩ := Initial.exists_good (L a) (hl a)
    let A := fun (t : K) e f => B e f + t * (C e f - B e f)
    have hv (t) : Valid (A t) := by
      intro e f hr he
      simp only [A,hB e f hr he,hC e f hr he]
      ring
    have ha (e f) : Reg (fun t => A t e f) :=
      (Reg.const _).add (Reg.param.mul (Reg.const _))
    have h0 : A 0 = B := by funext e f; simp [A]
    have h1 : A 1 = C := by funext e f; simp [A]
    have H : ∀ᶠ t in cofinite, ∀ b ∈ insert a s, Good (slotMap (L b) (phys (A t)).val) := by
      apply (eventually_all_finset _).mpr
      intro b h
      have hr := reg_read (fun _ => L b) A (fun _ _ => Reg.const _) ha
      rcases mem_insert.mp h with rfl | hh
      · exact good_open _ hr 1 (by rw [h1]; exact hc)
      · exact good_open _ hr 0 (by rw [h0]; exact hb _ hh)
    obtain ⟨t,ht⟩ := H.exists
    exact ⟨A t,hv t,ht⟩

/-- One common physical operator, over the original field, simultaneously
of maximal ambient rank at every parent in every degree. -/
theorem common [CharZero K] [Fintype I] (L : I → Parent K n) (hl : ∀ a i, L a i ≠ 0) :
    ∃ q : Op K n 2, act q.val (target K n).val = 0 ∧
      ∀ a, Good (slotMap (L a) q.val) := by
  obtain ⟨A,ha,hg⟩ := common_on L hl univ
  exact ⟨phys A,ha.ann,fun a => hg _ (mem_univ a)⟩

end PermAllN
