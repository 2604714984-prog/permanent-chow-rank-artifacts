module

public import PermExit1P2.SwapSlice

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

theorem flip (e : edge S T) : edge T S := ⟨e.2,e.1⟩

theorem diffUnique (h : (S \ T).card=1) (hi : i ∈ S) (hy : i ∉ T) : S \ T = {i} := by
  obtain ⟨j,f⟩ := card_eq_one.mp h
  have m : i ∈ S \ T := mem_sdiff.mpr ⟨hi,hy⟩
  rw [f,mem_singleton] at m
  rw [f,m]

theorem moveEdge {j : Fin n} (hi : i ∈ S) (hj : j ∉ S) :
    edge S (insert j (S.erase i)) := by
  have e : i ≠ j := fun h => hj (h ▸ hi)
  have g : S \ insert j (S.erase i) = {i} := by
    ext a
    by_cases f : a=i
    · simp [f,hi,e]
    simp [f];tauto
  have u : insert j (S.erase i) \ S = {j} := by
    ext a
    by_cases f : a=j
    · simp [f,hj]
    simp [f]
  simp [edge,g,u]

theorem swapBack {j : Fin n} (a : S \ T = {i}) (b : T \ S = {j}) :
    T = insert j (S.erase i) := by
  ext x
  have u : x ∈ S \ T ↔ x ∈ ({i} : Flags n) := by rw [a]
  have v : x ∈ T \ S ↔ x ∈ ({j} : Flags n) := by rw [b]
  simp only [mem_sdiff,mem_singleton,mem_insert,mem_erase] at u v ⊢
  tauto

theorem Full.missing (h : Full D U k l) (hu : i ∈ U) (a : S ∈ inside D i) :
    ((outside D i).filter (edge S)).card=l := by
  obtain ⟨hs,hi⟩ := mem_filter.mp a
  have e : (outside D i).filter (edge S) =
      (U \ S).image (fun j => insert j (S.erase i)) := by
    ext T
    constructor
    · intro q
      obtain ⟨ht,d⟩ := mem_filter.mp q
      obtain ⟨b,c⟩ := mem_filter.mp ht
      obtain ⟨j,g⟩ := card_eq_one.mp d.2
      have f : j ∈ T \ S := by simp [g]
      exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨h.agree _ b _ hs f,(mem_sdiff.mp f).2⟩,
        (swapBack (diffUnique d.1 hi c) g).symm⟩
    intro q
    obtain ⟨j,hj,rfl⟩ := mem_image.mp q
    have hj' := (mem_sdiff.mp hj).2
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.closed S hs i (mem_inter.mpr ⟨hi,hu⟩) j hj,
      by simp [show i ≠ j from fun e => hj' (e ▸ hi)]⟩,moveEdge hi hj'⟩
  rw [e,card_image_of_injOn,(h.count S hs).2]
  intro j hj r _ a
  have p : j ∈ insert r (S.erase i) := by dsimp only at a;rw [← a];exact mem_insert_self j (S.erase i)
  exact (mem_insert.mp p).resolve_right (fun f => (mem_sdiff.mp hj).2 (mem_of_mem_erase f))

theorem Full.present (h : Full D U k l) (hu : i ∈ U) (a : T ∈ outside D i) :
    ((inside D i).filter (fun S => edge S T)).card=k := by
  obtain ⟨ht,hi⟩ := mem_filter.mp a
  have e : (inside D i).filter (fun S => edge S T) =
      (T ∩ U).image (fun j => insert i (T.erase j)) := by
    ext S
    constructor
    · intro q
      obtain ⟨hs,d⟩ := mem_filter.mp q
      obtain ⟨b,c⟩ := mem_filter.mp hs
      obtain ⟨j,g⟩ := card_eq_one.mp d.2
      have f : j ∈ T \ S := by simp [g]
      exact mem_image.mpr ⟨j,mem_inter.mpr ⟨(mem_sdiff.mp f).1,h.agree _ ht _ b f⟩,
        (swapBack g (diffUnique d.1 c hi)).symm⟩
    intro q
    obtain ⟨j,hj,rfl⟩ := mem_image.mp q
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h.closed T ht j hj i (mem_sdiff.mpr ⟨hu,hi⟩),
      mem_insert_self _ _⟩,flip (moveEdge (mem_inter.mp hj).1 hi)⟩
  rw [e,card_image_of_injOn,(h.count T ht).1]
  intro j hj r _ a
  dsimp only at a
  by_contra f
  have u : j ∈ insert i (T.erase r) :=
    mem_insert_of_mem (mem_erase.mpr ⟨f,(mem_inter.mp hj).1⟩)
  rw [← a] at u
  exact (mem_insert.mp u).elim (fun e => hi (e ▸ (mem_inter.mp hj).1))
    (fun g => (mem_erase.mp g).1 rfl)

