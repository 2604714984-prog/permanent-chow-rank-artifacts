module

public import PermExit1P3.Margins
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset
open scoped Classical
universe u v w z
variable {ι : Type v} {K : Type u} [Field K] {Parent : Type w} {V : Type z}
  [AddCommGroup V] [Module K V] {n : ℕ} {U : P3UpstreamInterface}

structure WRun (U : P3UpstreamInterface) (n : ℕ) (term : Parent → V) (target : V)
    (L : ι → Parent) (weight : ι → K) (M : Finset ι) : Prop where
  num : NumericM U n
  table : ∑ i ∈ M, weight i • term (L i) = target
  nz : ∀ i ∈ M, weight i ≠ 0 ∧ term (L i) ≠ 0

structure Reads (ι : Type v) (n : ℕ) where
  width : ι → ℕ
  full : ι → Prop
  fullWidth : ∀ i, full i → width i = n
  phi : ι → ℕ → ℕ
  v : Finset ι → ι → ℕ
  shrink : ∀ E F : Finset ι, E ⊆ F → ∀ i, i ∉ F → v F i ≤ v E i

namespace Reads
variable (r : Reads ι n)
def tiny (i : ι) : Prop := ∀ j ≤ n, |(j:ℝ)-n/2| ≤ 4*(n:ℝ)^(3/4:ℝ)+10 →
  r.phi i j * n^12 ≤ n.choose j
def high (E : Finset ι) (i : ι) : Prop := n.choose (primary n) < 2*r.v E i
def scan (test : Bool) : Finset ι → List ι → Prop
  | _, [] => True
  | E, i::xs => (r.high E i ↔ test = true) ∧ scan test (insert i E) xs

theorem scanLow (E : Finset ι) (xs : List ι) (nd : xs.Nodup)
    (dis : ∀ i ∈ xs, i ∉ E) (stop : ∀ i ∈ xs, ¬r.high E i) :
    r.scan false E xs := by
  induction xs generalizing E with
  | nil => trivial
  | cons i xs ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    rw [scan]
    refine ⟨by simp [stop i (by simp)],ih (insert i E) nd' ?_ ?_⟩
    · intro j hj
      have ne : j ≠ i := by rintro rfl; contradiction
      simp [ne,dis j (by simp [hj])]
    · intro j hj h
      have ne : j ≠ i := by rintro rfl; contradiction
      have a := r.shrink E (insert i E) (subset_insert ..) j (by simp [ne,dis j (by simp [hj])])
      apply stop j (by simp [hj])
      unfold high at *
      omega

theorem greedy (E S : Finset ι) (dis : Disjoint E S) :
    ∃ H B : List ι, (H++B).Nodup ∧ (H++B).toFinset=S ∧
      r.scan true E H ∧ r.scan false (E ∪ H.toFinset) B := by
  by_cases h : ∃ i ∈ S, r.high E i
  · obtain ⟨i,hi,test⟩ := h
    have di : Disjoint (insert i E) (S.erase i) := by
      rw [Finset.disjoint_left] at *
      intro j hj hjs
      rcases mem_insert.mp hj with rfl|he
      · simp at hjs
      exact dis he (mem_of_mem_erase hjs)
    obtain ⟨H,B,nd,eq,hh,hb⟩ := greedy (insert i E) (S.erase i) di
    refine ⟨i::H,B,?_,?_,?_,?_⟩
    · have ni : i ∉ H++B := by
        intro m
        have := List.mem_toFinset.mpr m
        simp [eq] at this
      simp [nd,ni]
    · simp [eq,insert_erase hi]
    · exact ⟨by simp [test],hh⟩
    · simpa [Finset.union_insert,Finset.insert_union] using hb
  · push Not at h
    refine ⟨[],S.toList,by simpa using nodup_toList S,by simp,by trivial,?_⟩
    simp only [List.toFinset_nil,union_empty]
    exact r.scanLow E _ (nodup_toList _) (fun i hi he =>
      Finset.disjoint_left.mp dis he (mem_toList.mp hi)) (fun i hi => h i (mem_toList.mp hi))
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hi

def tail (M : Finset ι) := M.filter (fun i => r.width i ≤ n/2)
def middle (M : Finset ι) := M.filter (fun i => n/2 < r.width i ∧ r.width i ≤ midWidth n)
def whole (M : Finset ι) := M.filter r.full
def rest (M : Finset ι) := M \ (r.tail M ∪ r.middle M ∪ r.whole M)
def small (M : Finset ι) := (r.rest M).filter r.tiny
def hard (M : Finset ι) := r.rest M \ r.small M
def before (M : Finset ι) := r.middle M ∪ r.whole M

theorem decompose (M : Finset ι) (hn : 3 ≤ n) :
    Disjoint (r.middle M) (r.whole M) ∧ Disjoint (r.before M) (r.hard M) ∧
    Disjoint (r.before M ∪ r.hard M) (r.small M) ∧
    Disjoint (r.before M ∪ r.hard M ∪ r.small M) (r.tail M) ∧
    r.before M ∪ r.hard M ∪ r.small M ∪ r.tail M = M := by
  have k : midWidth n < n := by unfold midWidth; omega
  simp only [Finset.disjoint_left,Finset.ext_iff,before,hard,small,rest,tail,middle,whole,
    mem_union,mem_sdiff,mem_filter]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i a b
    have := r.fullWidth i b.2
    omega
  · grind
  · grind
  · intro i _ _
    have := r.fullWidth i
    grind
  · grind
end Reads

structure Split44 (r : Reads ι n) (M : Finset ι) where
  H : List ι
  B : List ι
  distinct : (H++B).Nodup
  cover : (H++B).toFinset = r.hard M
  high : r.scan true (r.before M) H
  low : r.scan false (r.before M ∪ H.toFinset) B

variable {r : Reads ι n} {M : Finset ι}

def Split44.enum (π : Split44 r M) : List ι :=
  (((r.middle M).toList ++ (r.whole M).toList) ++ (π.H++π.B)) ++
    (r.small M).toList ++ (r.tail M).toList

theorem appendDistinct (a b : List ι) (ha : a.Nodup) (hb : b.Nodup)
    (dis : Disjoint a.toFinset b.toFinset) : (a++b).Nodup := by
  rw [List.nodup_append]
  exact ⟨ha,hb,fun _ h₁ _ h₂ e => Finset.disjoint_left.mp dis
    (List.mem_toFinset.mpr h₁) (List.mem_toFinset.mpr (e.symm ▸ h₂))⟩

theorem Split44.ordered (π : Split44 r M) (hn : 3 ≤ n) :
    π.enum.Nodup ∧ π.enum.toFinset = M ∧ ∀ i, i ∈ r.whole M ↔ i ∈ M ∧ r.full i := by
  obtain ⟨a,b,c,d,e⟩ := r.decompose M hn
  unfold Reads.before at *
  refine ⟨?_,by simpa only [enum,List.toFinset_append,toList_toFinset,π.cover] using e,by simp [Reads.whole]⟩
  unfold enum
  apply appendDistinct _ _ _ (nodup_toList _) (by simpa only [List.toFinset_append,toList_toFinset,π.cover] using d)
  apply appendDistinct _ _ _ (nodup_toList _) (by simpa only [List.toFinset_append,toList_toFinset,π.cover] using c)
  apply appendDistinct _ _ _ π.distinct (by simpa only [List.toFinset_append,toList_toFinset,π.cover] using b)
  exact appendDistinct _ _ (nodup_toList _) (nodup_toList _) (by simpa using a)

theorem partition44 (r : Reads ι n) (M : Finset ι) (hn : 3 ≤ n) :
    ∃ π : Split44 r M, π.enum.Nodup ∧ π.enum.toFinset=M ∧
      ∀ i, i ∈ r.whole M ↔ i ∈ M ∧ r.full i := by
  obtain ⟨H,B,a,b,c,d⟩ := r.greedy _ _ (r.decompose M hn).2.1
  let π : Split44 r M := ⟨H,B,a,b,c,d⟩
  exact ⟨π,π.ordered hn⟩

end PermExit1P3
