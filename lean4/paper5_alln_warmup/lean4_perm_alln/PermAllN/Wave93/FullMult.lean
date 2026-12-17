module
public import PermAllN.Wave93.PowerMean

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V P : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup P] [Module K P] (T : P →ₗ[K] Module.End K V)
  (comm : ∀ a b, Commute (T a) (T b))

omit [FiniteDimensional K V] in
theorem pull_step (comm : ∀ a b, Commute (T a) (T b)) {A B : Submodule K V}
    (h : spread T A ≤ B) (p : P) :
    spread T (A.comap (T p)) ≤ B.comap (T p) := by
  apply iSup_le
  intro r
  rintro _ ⟨x,hx,rfl⟩
  change T p (T r x) ∈ B
  rw [show T p (T r x) = T r (T p x) from DFunLike.congr_fun (comm p r).eq x]
  exact h (spread_mem T r hx)

omit [FiniteDimensional K V] in
theorem push_step (comm : ∀ a b, Commute (T a) (T b)) {A B : Submodule K V}
    (h : spread T A ≤ B) (Z : Submodule K V) (p : P) :
    spread T (Z.map (T p) ⊔ A) ≤ (spread T Z).map (T p) ⊔ B := by
  apply iSup_le
  intro r
  rw [Submodule.map_sup]
  apply sup_le_sup _ ((le_iSup (fun q => A.map (T q)) r).trans h)
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  exact ⟨_,spread_mem T r hx,DFunLike.congr_fun (comm p r).eq x⟩

theorem first_slice {A B W : Submodule K V} (h : spread T A ≤ B)
    (ht : cost (spread T W) B ≠ 0) :
    ∃ p, 0 < cost (W.map (T p)) B ∧ cost (W.map (T p)) B ≤ cost W A := by
  have he : ∃ p, ¬ W.map (T p) ≤ B := by
    by_contra! he
    exact ht (cost_zero.mpr (iSup_le he))
  obtain ⟨p,hp⟩ := he
  refine ⟨p,Nat.pos_of_ne_zero (mt cost_zero.mp hp),?_⟩
  rw [← cost_pull]
  exact cost_anti _ (fun x hx => h (spread_mem T p hx))

/- Order the contractions by choosing one coordinate first, then work modulo
its image. On the dual this is the filtration by the first nonzero slice. -/
include comm in
theorem contract_bound (U : Submodule K V) (r : ℕ) (A B : Submodule K V)
    (h : spread T A ≤ B) (ht : cost (iter T U (r+1)) B ≠ 0) :
    cost (iter T U (r+1)) B ^ r ≤ cost (iter T U r) A ^ (r+1) ∧
    (r = 1 → cost (iter T U (r+1)) B ≤ (cost (iter T U r) A + 1).choose 2) := by
  induction r generalizing A B with
  | zero =>
    obtain ⟨_,hp,he⟩ := first_slice T (W := U) h ht
    exact ⟨by rw [pow_zero,pow_one]; exact hp.trans_le he,by simp⟩
  | succ r outer =>
    induction m : cost (iter T U (r+1+1)) B using Nat.strong_induction_on generalizing A B with
    | ind k ih =>
      let Z := iter T U r
      let W := spread T Z
      let X := spread T W
      change cost X B = k at m
      change cost X B ≠ 0 at ht
      obtain ⟨p,hp,he⟩ := first_slice T (W := W) h ht
      let C := W.map (T p) ⊔ B
      let D := Z.map (T p) ⊔ A
      have h₁ : cost (W.map (T p)) B + cost X C = k :=
        (cost_split (show W.map (T p) ≤ X from le_iSup (fun q => W.map (T q)) p) B).trans m
      have h₂ : cost (Z.map (T p)) A + cost W D = cost W A :=
        cost_split (le_iSup (fun q => Z.map (T q)) p) A
      have hl : cost (W.map (T p)) B ^ r ≤ cost (Z.map (T p)) A ^ (r+1) := by
        rw [← cost_pull,← cost_pull]
        apply (outer _ _ (pull_step T comm h p) _).1
        change cost W _ ≠ 0
        rw [cost_pull]; exact hp.ne'
      have hr : cost X C ^ (r+1) ≤ cost W D ^ (r+1+1) ∧
          (r+1=1 → cost X C ≤ (cost W D + 1).choose 2) := by
        by_cases e : cost X C = 0
        · simp [e]
        exact ih _ (by omega) D C (push_step T comm h Z p) e rfl
      change k ^ (r+1) ≤ cost W A ^ (r+1+1) ∧
        (r+1=1 → k ≤ (cost W A + 1).choose 2)
      constructor
      · rw [← h₁,pow_succ (cost W A),mul_comm (cost W A ^ (r+1)),← h₂]
        apply merge_bound (by omega)
        · rw [pow_succ,mul_comm]
          exact Nat.mul_le_mul (he.trans_eq h₂.symm) hl
        rw [pow_succ (cost W D) (r+1),mul_comm] at hr
        exact hr.1.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
      · intro e
        have hx : 0 < cost (Z.map (T p)) A := by
          have ha := pow_pos hp r
          by_contra! hb
          rw [Nat.eq_zero_of_le_zero hb,zero_pow (by omega : r+1 ≠ 0)] at hl
          omega
        rw [← h₁,← h₂]
        exact triangle_step hx (he.trans_eq h₂.symm) (hr.2 e)


include comm in
theorem full_mult (U A H X : Submodule K V) (r : ℕ) (hr : 2 ≤ r)
    (ha : A ≤ H) (hh : iter T U (r-1) ≤ H) (hx : iter T U r = X)
    (ht : spread T A ≤ X) :
    let t := finrank K X - finrank K (spread T A)
    let d := finrank K H - finrank K A
    t^(r-1) ≤ d^r ∧ (r = 2 → t ≤ (d+1).choose 2) := by
  rw [← cost_le ht,← cost_le ha,← hx]
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simp only [Nat.succ_sub_one] at *
  by_cases h : cost (iter T U (s+1)) (spread T A) = 0
  · simp [h,zero_pow (by omega : s ≠ 0)]
  have b := contract_bound T comm U s A (spread T A) le_rfl h
  have a := cost_mono hh A
  exact ⟨b.1.trans (Nat.pow_le_pow_left a _),fun e =>
    (b.2 (by omega)).trans (Nat.choose_le_choose _ (by omega))⟩

end PermAllN.Wave93
