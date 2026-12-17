module
public import PermAllN.Wave93.IdealPower
public import PermAllN.Wave93.ThresholdCuts

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem image_charge (Z B R S : Submodule K V) (f : Module.End K V)
    (hz : Z ≤ B ⊔ S.map f) (hrs : R ≤ S) (hr : R ≤ B.comap f) :
    cost Z B + finrank K R ≤ finrank K S := by
  have ha := cost_mono hz B
  have hb : cost (B ⊔ S.map f) B = cost (S.map f) B := by
    rw [cost,cost,sup_comm B,sup_assoc,sup_idem]
  rw [hb,← cost_pull] at ha
  have c := cost_anti S hr
  rw [cost_le hrs] at c
  have := Submodule.finrank_mono hrs
  omega

variable [Fintype I] [CharZero K] (L : I → Parent K n) (q : J K n 2)

theorem flag_budget (j : ℕ) (hp : ∀ r, rk (pencil L j r) ≤ rk (pencil L j q)) (t : ℕ) :
    (∑ s ∈ Finset.range t, cost (mixedProducts L q j (s+1)) (trueF L j (s+1))) +
      finrank K (trueFlag L q j 1) ≤ finrank K (trueFlag L q j (t+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,add_right_comm]
    have h := image_charge _ _ _ _ _ (ideal_GP_plus L q j hp t) (flag_step L q j (t+1))
      (show trueFlag L q j (t+1) ≤ (trueF L j (t+1)).comap (action L q ^ (t+1)) from
        inf_le_right)
    exact (Nat.add_le_add_right ih _).trans (by rw [add_comm]; exact h)

omit [Fintype I] in
theorem TrueTable_GP_plus {m : ℕ} (T : Table K n m) (h : TrueTable T.w T.L) :
    let A := parents T
    ∃ p : J K n 2, (∀ i, Good (slotMap (A i) p.val.val)) ∧
      (∀ j ≤ n, ∀ r, rk (pencil A j r) ≤ rk (pencil A j p)) ∧
      (∀ j ≤ n, ∀ s, mixedProducts A p j (s+1) ≤ trueF A j (s+1) ⊔
        (trueFlag A p j (s+2)).map (action A p ^ (s+1))) ∧
      (∀ j ≤ n, ∀ t, (∑ s ∈ Finset.range t, cost (mixedProducts A p j (s+1)) (trueF A j (s+1))) +
        finrank K (trueFlag A p j 1) ≤ finrank K (trueFlag A p j (t+1))) ∧
      ∀ k l, k+l=n → 2*k ≤ n+2 → 2*l ≤ n+2 →
        (active T).card * n.choose k + n.choose k ^ 2 =
          arm (fun i => n.choose i ^ 2) k + arm (fun i => n.choose i ^ 2) l +
          arm (paid A) k + arm (paid A) l + slack A k l := by
  intro A
  obtain ⟨ht,hw,hl,_⟩ := reduced T h
  obtain ⟨p,hp,hg,_⟩ := common_pencil A hl
  refine ⟨p,hg,hp,fun j hj => ideal_GP_plus A p j (hp j hj),
    fun j hj => flag_budget A p j (hp j hj),?_⟩
  intro k l hk ha hb
  have e := C1 ht hw hl hk ha hb
  rw [Fintype.card_coe] at e
  exact e

end PermAllN.Wave93
