module

public import PermExit1P2.CircuitParent
public import PermExit1P2.Enumerator

@[expose] public section
noncomputable section
namespace Perm86.P2.Circuit
open Real Finset Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {t i : Fin n}

theorem pairTest (K : Type u) [Field K] [CharZero K] (t : Fin n)
    {S : Flags n} {i p : Fin n} (hi : i ∉ S) (hp : p ∉ S) (h : i ≠ p) :
    columns K t i ∉ slotSpan (columns K t) S := by
  obtain ⟨g,e⟩ := detect K t {i,p} (by simp [h])
  have a : slotSpan (columns K t) S ≤ LinearMap.ker g := by
    apply span_le.mpr
    rintro _ ⟨k,hk,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_contra hn
    have u := (e k).mp hn
    simp at u
    rcases u with rfl|rfl
    · exact hi hk
    exact hp hk
  exact fun k => (e i).mpr (by simp) (LinearMap.mem_ker.mp (a k))

theorem proper (K : Type u) [Field K] [CharZero K] (t : Fin n)
    (S : Flags n) {p : Fin n} (hp : p ∉ S) : nullity (columns K t) S = 0 := by
  induction S using Finset.induction_on with
  | empty =>
    unfold nullity slotSpan
    rw [coe_empty,Set.image_empty,span_empty]
    simp [dim]
  | @insert i S hi ih =>
    have h : i ≠ p := by rintro rfl;exact hp (mem_insert_self ..)
    have a : p ∉ S := fun g => hp (mem_insert_of_mem g)
    rw [nullityFree _ _ _ (pairTest K t hi a h),ih a]

theorem full (K : Type u) [Field K] [CharZero K] (t : Fin n) :
    nullity (columns K t) univ = 1 := by
  have h : columns K t t ∈ slotSpan (columns K t) (univ.erase t) := by
    rw [columns,ite_eq_left rfl]
    apply neg_mem
    apply sum_mem
    intro i hi
    have e : unitAt K i = columns K t i := by rw [columns,ite_eq_right (mem_erase.mp hi).1]
    exact e.symm ▸ (show columns K t i ∈ slotSpan (columns K t) (univ.erase t) from
      subset_span ⟨i,hi,rfl⟩)
  have e := closedSpan _ _ _ h (notMem_erase t univ)
  rw [insert_erase (mem_univ _),proper K t _ (notMem_erase t univ),zero_add] at e
  exact e

theorem circuit (K : Type u) [Field K] [CharZero K] (t : Fin n) (S : Flags n) :
    0 < nullity (columns K t) S ↔ S = univ := by
  by_cases e : S = univ
  · simp [e,full]
  obtain ⟨p,hp⟩ : ∃ p, p ∉ S := by
    by_contra! w
    exact e (eq_univ_iff_forall.mpr w)
  simp [proper K t S hp,e]

