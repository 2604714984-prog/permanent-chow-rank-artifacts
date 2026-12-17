module

public import PermExit1P2.Circuit

@[expose] public section
noncomputable section
namespace Perm86.P2.Circuit
open Real Finset Module Submodule
universe u
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {t i : Fin n}

def unitAt (K : Type u) [Field K] (i : Fin n) : Fin n × Fin n → K :=
  Pi.single (i,i) 1

def columns (K : Type u) [Field K] (t : Fin n) : Parent K n :=
  fun i => if i=t then -(∑ j ∈ univ.erase t, unitAt K j) else unitAt K i

def probe (v : Fin n → K) : (Fin n × Fin n → K) →ₗ[K] K :=
  ∑ i, v i • LinearMap.proj (i,i)

omit [CharZero K] in
theorem probeUnit (v : Fin n → K) (i : Fin n) :
    probe v (unitAt K i) = v i := by
  rw [probe,LinearMap.sum_apply,sum_eq_single i]
  · simp [unitAt]
  · intro k _ h
    simp [unitAt,h]
  simp

omit [CharZero K] in
theorem evaluate (v : Fin n → K) (h : ∑ i, v i = 0) (i t : Fin n) :
    probe v (columns K t i) = v i := by
  by_cases e : i=t
  · subst i
    rw [columns,ite_eq_left rfl,map_neg,map_sum]
    simp only [probeUnit]
    rw [← add_sum_erase _ v (mem_univ t)] at h
    exact neg_eq_of_add_eq_zero_left h
  rw [columns,ite_eq_right e,probeUnit]

def values (K : Type u) [Field K] (S : Flags n) (p : Fin n) (i : Fin n) : K :=
  (if i ∈ S then 1 else 0) - (if i=p then S.card else 0 : K)

omit [CharZero K] in
theorem balanced (K : Type u) [Field K] (S : Flags n) (p : Fin n) :
    ∑ i, values K S p i = 0 := by
  unfold values
  rw [sum_sub_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp

theorem detect (K : Type u) [Field K] [CharZero K] (t : Fin n)
    (S : Flags n) (h : 2 ≤ S.card) :
    ∃ g : (Fin n × Fin n → K) →ₗ[K] K, ∀ i, g (columns K t i) ≠ 0 ↔ i ∈ S := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<S.card by omega)
  refine ⟨probe (values K S p),fun i => ?_⟩
  rw [evaluate _ (balanced _ _ _)]
  by_cases e : i=p
  · have w : (1:K) ≠ (S.card:K) := by exact_mod_cast (show 1 ≠ S.card by omega)
    simp [values,e,hp,sub_ne_zero.mpr w]
  by_cases a : i ∈ S <;> simp [values,e,a]

