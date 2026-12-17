module

public import PermExit1P3.Bridge
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset Book Split44 Module
open scoped Classical
universe u v w z
variable {ι : Type v} {K : Type u} [Field K] {Parent : Type w} {V : Type z}
  [AddCommGroup V] [Module K V] {n : ℕ} {U : P3UpstreamInterface}
  {term : Parent → V} {target : V} {L : ι → Parent} {weight : ι → K}
  {M : Finset ι}

structure Realization (U : P3UpstreamInterface) (n : ℕ) (term : Parent → V) (target : V)
    (L : ι → Parent) (K : Type u) [Field K] [Module K V] where
  reads : Reads ι n
  ranks : Finset ι → ℕ → Submodule K V
  board : ℕ → Submodule K V
  finiteBoard : ∀ j, Module.Finite K (board j)
  rankBoard : ∀ j ≤ n, (finrank K (board j):ℝ) = (layer n j)^2
  ledger : ∀ {w : ι → K} {S}, WRun U n term target L w S → Book n S
  contact : ∀ {w : ι → K} {S} (run : WRun U n term target L w S) (E : Finset ι), E ⊆ S → ∀ j ≤ n,
    (finrank K (board j ⊓ ranks E j : Submodule K V):ℝ) = (ledger run).c E j
  transport : ∀ {w : ι → K} {S} (run : WRun U n term target L w S)
    (ord : Split44 reads S), Transport ord (ledger run)
  upstream : ∀ {w : ι → K} {S} (run : WRun U n term target L w S)
    (ord : Split44 reads S), UpstreamRun U w (transport run ord) ranks board

variable (F : Realization U n term target L K)

def Realization.input (run : WRun U n term target L weight M) (ord : Split44 F.reads M) :
    (F.transport run ord).Data :=
  (F.upstream run ord).data run.num

include F in
theorem supportBound (run : WRun U n term target L weight M) : G n ≤ M.card := by
  obtain ⟨ord,_⟩ := partition44 F.reads M run.num.1
  exact (F.transport run ord).lengthBound (F.input run ord)

variable [Fintype ι]

def supportSet (term : Parent → V) (L : ι → Parent) (weight : ι → K) :=
  univ.filter (fun i => weight i ≠ 0 ∧ term (L i) ≠ 0)

theorem supportRun (num : NumericM U n) (ht : ∑ i, weight i • term (L i) = target) :
    WRun U n term target L weight (supportSet term L weight) := by
  refine ⟨num,?_,fun _ hi => (mem_filter.mp hi).2⟩
  rw [← ht]
  apply sum_subset (filter_subset ..)
  intro i hi he
  by_cases h : weight i=0
  · rw [h,zero_smul]
  by_cases g : term (L i)=0
  · rw [g,smul_zero]
  exact False.elim (he (mem_filter.mpr ⟨hi,h,g⟩))

include F

theorem lowerMAll (num : NumericM U n) (ht : ∑ i, weight i • term (L i) = target) :
    G n ≤ Fintype.card ι :=
  (supportBound F (supportRun num ht)).trans (card_le_univ _)

theorem supportOfLength (num : NumericM U n) (ht : ∑ i, weight i • term (L i) = target)
    (len : Fintype.card ι = G n) : ∀ i, weight i ≠ 0 ∧ term (L i) ≠ 0 := by
  have h := supportBound F (supportRun num ht)
  have e : supportSet term L weight = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,len]; exact h)
  intro i
  have k : i ∈ supportSet term L weight := by rw [e]; simp
  exact (mem_filter.mp k).2

theorem equalitySupportW (num : NumericM U n) (ht : ∑ i, weight i • term (L i) = target)
    (len : Fintype.card ι = G n) :
    LinearIndependent K (fun i => term (L i)) ∧ ∀ i, weight i ≠ 0 ∧ term (L i) ≠ 0 := by
  refine ⟨Fintype.linearIndependent_iff.mpr ?_,supportOfLength F num ht len⟩
  intro g hg i
  by_contra ne
  let w' : ι → K := fun j => weight j - weight i/g i*g j
  have eq : ∑ j, w' j • term (L j) = target := by
    simp only [w',sub_smul,mul_smul,sum_sub_distrib,← smul_sum,hg,smul_zero,sub_zero,ht]
  have k := (supportOfLength F num eq len i).1
  exact k (by unfold w'; rw [div_mul_cancel₀ _ ne,sub_self])

omit [Fintype ι] in
theorem boardInclusion (run : WRun U n term target L weight M) (ord : Split44 F.reads M)
    (j : ℕ) (hj : j ≤ n) : F.board j ≤ F.ranks M j := by
  let _ :=  F.finiteBoard j
  have e := F.contact run M (Subset.refl _) j hj
  rw [(F.input run ord).pair.fill j hj,← F.rankBoard j hj] at e
  have h : finrank K (F.board j ⊓ F.ranks M j : Submodule K V) = finrank K (F.board j) := by
    exact_mod_cast e
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq inf_le_left h)

end PermExit1P3
