module

public import PermExit1.MergePlan
public import PermExit1.MergeMark
public import PermExit1P3

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n}

open F4_0

theorem derivativeCover {w : ι → K} (ht : TrueTable w L) (hn : 1 ≤ n) : T0 L hn := by
  rw [T0,sum_spaces,← show PermExit1.eval w L = target K n from ht]
  rintro _ ⟨x,rfl⟩
  change diff hn x (∑ i, w i • term (L i)) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [map_smul]
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.smul_mem (range ((diff hn).flip (term (L i)))) _ (mem_range_self _ x)))

end Perm86.Merge

namespace Perm86.TopLevel
open PermExit1 PermExit1.F4_0 Finset Perm86.Merge
open PermExit1.F4_Chi.Kernel
universe u v
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)

theorem T_degree (n : ℕ) (hn : N_T.{u} ≤ n) : 1 ≤ n :=
  (show 1 ≤ 3 by decide).trans (N_T_spec.1.trans hn)

theorem covered (ι : Type v) [Fintype ι] (L : ι → Parent K n)
    (hn : N_T.{u} ≤ n) (cov : T0 L (T_degree n hn)) :
    G n ≤ Fintype.card ι ∧ (Fintype.card ι = G n →
      (∀ i, term (L i) ≠ 0) ∧ Complete L univ ∧ Delta L = n-1 ∧ delta L = n-1) := by
  classical
  have num := N_T_spec.2 n hn
  have n3 := num.1
  have tc := (cover_eq L (by omega)).mp cov
  have base := PermExit1P3C.lowerT K n ι L actualPlan.{u} n3 num tc (slots L _) (hooks L _)
  refine ⟨base.1, fun len => ?_⟩
  have short : ∀ m < G n, ∀ A : Fin m → Parent K n, (∀ i, term (A i) ≠ 0) →
      ¬T0 A (by omega) := by
    intro m hm A _ hA
    have h := (PermExit1P3C.lowerT K n _ A actualPlan.{u} n3 num ((cover_eq A _).mp hA)
      (slots A _) (hooks A _)).1
    rw [Fintype.card_fin] at h
    exact hm.not_ge h
  obtain ⟨lift⟩ := PermExit1P3C.chooseLift K n ι L n3 tc
  obtain ⟨D,hd,hit,first,eq,nz⟩ :=
    PermExit1P3C.handoffT K n ι L actualPlan.{u} n3 lift num len tc (slots L _) (hooks L _)
  let p := PermExit1P3C.lastSrc n .ordArm
  let s := PermExit1P3C.headDeg n .ordArm
  let l := PermExit1P3C.endDeg n .ordArm
  obtain ⟨hp,hs,hl⟩ := (PermExit1P3C.endpointsT actualPlan.{u} n num).2.2.2.2.2.2 .ordArm
  have he := PermExit1P3C.lastSrc_le_n n n3 .ordArm
  have lim : p+5 ≤ n := by
    obtain ⟨_,_,_,⟨W⟩,_⟩ := num
    exact (W.last .ordArm).2.2.2.1
  have le : 2 ≤ s ∧ s ≤ p ∧ p < n := by change 2 ≤ s at hs; change s+2 ≤ p at hl; omega
  have hp' : 2 ≤ p ∧ p+2 = l ∧ l ≤ n ∧ p < n := by
    change p+2 = l at hp
    omega
  have full : Full L n3 D := hd
  let a := PermExit1P3C.ordinary K n ι L (by omega)
  have hhit : loss L (by omega) D p he = 0 := (r_eq a D p he).trans hit
  have fe : First L n3 D (l%2) (by omega) := by
    intro τ t
    exact ((congrArg (n.choose (l%2) * ·)
      (inc_eq a (prior τ t) (τ t) (l%2+2) (by omega)).2).trans (first τ t)).trans
        (congrArg (n.choose (l%2+2) * ·) (inc_eq a (prior τ t) (τ t) (l%2) (by omega)).1.symm)
  have ke : kRank L (by omega) univ s (by omega) = kRank L (by omega) D s (by omega) :=
    ((k_eq a univ s _).trans eq).trans (k_eq a D s _).symm
  have sp := (F4_T.T.contact L n3 D p ⟨hp'.1,hp'.2.2.2⟩ hhit).2.1
  have same := F4_T.T.commonKernel (fun _ hj => F3.doubleShadow hj) nz full p l hp' hhit fe
  have lines := F4_T.T.linesD L n3 nz D full sp same
  have allL := F4_T.T.allLines L n3 nz D p s le hhit ke lines
  obtain ⟨ne,_,finish⟩ := F4_T.T.complete L n3 cov len short
  exact ⟨ne,finish allL,(tangent L n3 (finish allL)).2.2⟩

end Perm86.TopLevel
