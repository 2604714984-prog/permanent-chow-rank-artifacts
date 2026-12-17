module

public import PermExit1.CommonRank

/-!
# Prefix restrictions and successive quotients

The last prefix kernel and the dimension outside the accumulated image are
retained. No spanning assumption is made on the arm.
-/

@[expose] public section
noncomputable section
namespace PermExit1

open Module LinearMap Finset

universe u v w x
variable {K : Type u} [Field K]

section Prefix

variable {t : ℕ} {U : Type w} [AddCommGroup U] [Module K U]
  {V : Fin t → Type x} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  (π : ∀ i, U →ₗ[K] V i) (S : Submodule K U)

/-- Only the coordinates strictly preceding the cutoff are killed. -/
def «prefix» (l : Fin (t+1)) : Submodule K U :=
  S ⊓ ⨅ i : Fin t, ⨅ _ : i.val < l.val, ker (π i)

theorem mem_prefix (l : Fin (t+1)) (x : U) :
    x ∈ «prefix» π S l ↔ x ∈ S ∧ ∀ i : Fin t, i.val < l.val → x ∈ ker (π i) := by
  simp only [«prefix», Submodule.mem_inf, Submodule.mem_iInf]

theorem prefix_empty : «prefix» π S 0 = S := by
  ext x
  simp [mem_prefix]

theorem prefix_last : «prefix» π S (Fin.last t) = S ⊓ ⨅ i, ker (π i) := by
  ext x
  simp [mem_prefix, Submodule.mem_iInf]

theorem prefix_succ (i : Fin t) :
    «prefix» π S i.succ = «prefix» π S i.castSucc ⊓ ker (π i) := by
  ext x
  rw [mem_prefix, Submodule.mem_inf, mem_prefix, Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun k hk ↦ h k (by omega)⟩, h i (by omega)⟩
  · rintro ⟨⟨hx, h⟩, hi⟩
    refine ⟨hx, fun k hk ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
    · exact h k hlt
    · exact Fin.ext heq ▸ hi

variable [FiniteDimensional K U]

theorem stepRank (i : Fin t) :
    finrank K («prefix» π S i.castSucc) =
      rk ((π i).domRestrict («prefix» π S i.castSucc)) + finrank K («prefix» π S i.succ) := by
  rw [prefix_succ, restrict_rank_add]

theorem prefix_sum :
    (∑ i, rk ((π i).domRestrict («prefix» π S i.castSucc))) +
      finrank K ↥(S ⊓ ⨅ i, ker (π i)) = finrank K S := by
  let d := fun l ↦ finrank K («prefix» π S l)
  have e := (Fin.sum_univ_castSucc d).symm.trans (Fin.sum_univ_succ d)
  have h := sum_congr (s₁ := univ) rfl (fun i _ ↦ stepRank π S i)
  dsimp only [d] at e
  rw [h, sum_add_distrib, prefix_last, prefix_empty] at e
  omega

end Prefix

/-- Depth domains and codomains are coordinate spaces computed from the stored ranks. -/
structure DepthData (K : Type u) [Field K] (S : Type v) (V : Type w)
    [AddCommGroup V] [Module K V] where
  rU : S → ℕ
  rW : S → ℕ
  A : ∀ s, (Fin (rU s) → K) →ₗ[K] V
  T : ∀ s, (Fin (rU s) → K) →ₗ[K] (Fin (rW s) → K)

variable {S : Type v} {V : Type w} [AddCommGroup V] [Module K V]
    (D : DepthData K S V)

abbrev DepthData.U (s : S) := Fin (D.rU s) → K
abbrev DepthData.W (s : S) := Fin (D.rW s) → K

def armImage : Submodule K V := ⨆ s, range (D.A s)

abbrev armOutside (J : Submodule K V) := ↥J ⧸ (armImage D).comap J.subtype

variable [LinearOrder S]

def deep (s : S) : Submodule K V := ⨆ t, ⨆ _ : s < t, range (D.A t)

def barA (s : S) : D.U s →ₗ[K] (V ⧸ deep D s) :=
  (deep D s).mkQ ∘ₗ D.A s

theorem balance (s : S) :
    rk (barA D s) + rk ((D.T s).domRestrict (ker (barA D s))) =
      rk (D.T s) + rk ((barA D s).domRestrict (ker (D.T s))) := by
  obtain ⟨hl, hr⟩ := joinRank (barA D s) (D.T s)
  exact hl.symm.trans hr

theorem balance_zero_target (s : S) (ht : D.T s = 0) :
    rk (barA D s) = rk ((barA D s).domRestrict (ker (D.T s))) := by
  have h := balance D s
  rw [ht] at h ⊢
  have hz : (0 : D.U s →ₗ[K] D.W s).domRestrict (ker (barA D s)) = 0 := rfl
  rw [hz, rk, rk, rk, rk, LinearMap.range_zero, finrank_bot, add_zero,
    LinearMap.range_zero, finrank_bot, zero_add] at h
  exact h

variable [FiniteDimensional K V]

theorem barA_dim (s : S) :
    rk (barA D s) + finrank K (deep D s) = finrank K ↥(range (D.A s) ⊔ deep D s) := by
  have h := restrict_rank_add (deep D s).mkQ (range (D.A s))
  have h' := Submodule.finrank_sup_add_finrank_inf_eq (range (D.A s)) (deep D s)
  rw [rk, range_domRestrict, Submodule.ker_mkQ] at h
  rw [rk, barA, range_comp]
  omega

omit [LinearOrder S] in
theorem armOutside_dim (J : Submodule K V) (hsub : ∀ s, range (D.A s) ≤ J) :
    finrank K (armOutside D J) + finrank K (armImage D) = finrank K J := by
  have h := ((armImage D).comap J.subtype).finrank_quotient_add_finrank
  rw [← J.finrank_map_subtype_eq, Submodule.map_comap_subtype,
    inf_eq_right.mpr (show armImage D ≤ J from iSup_le hsub)] at h
  exact h

omit [LinearOrder S] in
theorem armOutside_empty [IsEmpty S] (J : Submodule K V) :
    finrank K (armOutside D J) = finrank K J := by
  have h := armOutside_dim D J (fun s ↦ isEmptyElim s)
  have he : armImage D = ⊥ := by unfold armImage; simp
  have hz : finrank K (armImage D) = 0 := by rw [he, finrank_bot]
  rw [hz, add_zero] at h
  exact h

variable [Fintype S]

theorem successive : ∑ s, rk (barA D s) = finrank K (armImage D) := by
  have h (E : Finset S) (ht : ∀ s ∈ E, ∀ t, s < t → t ∈ E) :
      ∑ s ∈ E, rk (barA D s) = finrank K ↥(⨆ s ∈ E, range (D.A s)) := by
    induction E using Finset.induction_on_min with
    | empty =>
      have he : (⨆ s ∈ (∅ : Finset S), range (D.A s)) = ⊥ := by simp
      rw [sum_empty, he, finrank_bot]
    | insert a E ha ih =>
      have hu : ∀ t, a < t → t ∈ E := by
        intro t hlt
        exact (mem_insert.mp (ht a (mem_insert_self _ _) t hlt)).resolve_left (ne_of_gt hlt)
      have e : deep D a = ⨆ s ∈ E, range (D.A s) := by
        refine le_antisymm (iSup₂_le fun t hlt ↦ le_iSup₂_of_le t (hu t hlt) le_rfl) ?_
        exact iSup₂_le fun t ht' ↦ le_iSup₂_of_le t (ha t ht') le_rfl
      rw [sum_insert (fun h ↦ lt_irrefl a (ha a h)), ih (fun s hs t hst ↦ hu t ((ha s hs).trans hst)),
        Finset.iSup_insert, ← e, barA_dim]
  have he := h univ (fun _ _ t _ ↦ mem_univ t)
  have hall : (⨆ s ∈ (univ : Finset S), range (D.A s)) = armImage D := by simp [armImage]
  rw [hall] at he
  exact he

def Dloss : ℚ := ∑ s, (rk ((D.T s).domRestrict (ker (barA D s))) : ℚ)

def Ucredit (J : Submodule K V) (lab : S → ℚ) : ℚ :=
  (finrank K (armOutside D J) : ℚ) +
    ∑ s, ((rk (D.T s) : ℚ) - lab s + rk ((barA D s).domRestrict (ker (D.T s))))

omit [FiniteDimensional K V] in
theorem armCredit_nonneg (J : Submodule K V) (lab : S → ℚ) (hb : ∀ s, lab s ≤ rk (D.T s)) :
    0 ≤ Ucredit D J lab := by
  apply add_nonneg (Nat.cast_nonneg _)
  apply sum_nonneg
  exact fun s _ ↦ add_nonneg (sub_nonneg.mpr (hb s)) (Nat.cast_nonneg _)

theorem armBalance (J : Submodule K V) (hsub : ∀ s, range (D.A s) ≤ J) (lab : S → ℚ) :
    Dloss D + finrank K J = Ucredit D J lab + ∑ s, lab s := by
  have h := sum_congr (s₁ := univ) rfl (fun s _ ↦ balance D s)
  rw [sum_add_distrib, sum_add_distrib, successive] at h
  have h₁ := congrArg (Nat.cast : ℕ → ℚ) h
  have h₂ := congrArg (Nat.cast : ℕ → ℚ) (armOutside_dim D J hsub)
  simp only [Nat.cast_add, Nat.cast_sum] at h₁ h₂
  unfold Dloss Ucredit
  rw [sum_add_distrib, sum_sub_distrib]
  linear_combination h₁ - h₂

end PermExit1
