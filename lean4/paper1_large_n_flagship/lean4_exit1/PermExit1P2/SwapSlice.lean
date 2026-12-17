module

public import PermExit1P2.OrderLaw

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

namespace Swap

variable {n k l : ℕ} {U S T : Flags n} {D : Finset (Flags n)} {i : Fin n}

abbrev edge (S T : Flags n) := (S \ T).card=1 ∧ (T \ S).card=1



def inside (D : Finset (Flags n)) (i : Fin n) := D.filter (i ∈ ·)
def outside (D : Finset (Flags n)) (i : Fin n) := D.filter (i ∉ ·)

structure Full (D : Finset (Flags n)) (U : Flags n) (k l : ℕ) : Prop where
  size : U.card=k+l
  count : ∀ S ∈ D, (S ∩ U).card=k ∧ (U \ S).card=l
  agree : ∀ S ∈ D, ∀ T ∈ D, S \ T ⊆ U
  closed : ∀ S ∈ D, ∀ i ∈ S ∩ U, ∀ j ∈ U \ S, insert j (S.erase i) ∈ D

theorem Full.layer (n k : ℕ) (h : k ≤ n) :
    Full ((univ : Flags n).powersetCard k) univ k (n-k) := by
  constructor
  · simp;omega
  · intro S hs
    have e := (mem_powersetCard.mp hs).2
    simp [e,← compl_eq_univ_sdiff,card_compl]
  · intros;exact subset_univ _
  intro S hs i hi j hj
  have f : j ∉ S.erase i := fun a => (mem_sdiff.mp hj).2 (mem_of_mem_erase a)
  refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
  rw [card_insert_of_notMem f,card_erase_of_mem (mem_inter.mp hi).1]
  have := (mem_powersetCard.mp hs).2
  have := card_pos.mpr (show S.Nonempty from ⟨i,(mem_inter.mp hi).1⟩)
  omega

theorem Full.yes (h : Full D U k l) (hi : i ∈ U) (hk : 0 < k) :
    Full (inside D i) (U.erase i) (k-1) l := by
  constructor
  · rw [card_erase_of_mem hi,h.size];omega
  · intro S hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    rw [show S ∩ U.erase i = (S ∩ U).erase i by ext; simp; tauto,
      show U.erase i \ S = U \ S by ext j;by_cases e : j=i <;> simp [e,b],
      card_erase_of_mem (mem_inter.mpr ⟨b,hi⟩),(h.count S a).1,(h.count S a).2]
    exact ⟨rfl,rfl⟩
  · intro S hs T ht j hj
    have g := mem_filter.mp ht
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hj).2 (e.symm ▸ g.2),
      h.agree S (mem_filter.mp hs).1 T g.1 hj⟩
  intro S hs j hj r hr
  obtain ⟨a,b⟩ := mem_filter.mp hs
  obtain ⟨e,f⟩ := mem_inter.mp hj
  obtain ⟨u,v⟩ := mem_sdiff.mp hr
  exact mem_filter.mpr ⟨h.closed S a j (mem_inter.mpr ⟨e,mem_of_mem_erase f⟩)
    r (mem_sdiff.mpr ⟨mem_of_mem_erase u,v⟩),
    mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp f).1.symm,b⟩)⟩

theorem Full.no (h : Full D U k l) (hi : i ∈ U) (hl : 0 < l) :
    Full (outside D i) (U.erase i) k (l-1) := by
  constructor
  · rw [card_erase_of_mem hi,h.size];omega
  · intro S hs
    obtain ⟨a,b⟩ := mem_filter.mp hs
    rw [show S ∩ U.erase i = S ∩ U by ext j;by_cases e : j=i <;> simp [e,b],
      show U.erase i \ S = (U \ S).erase i by ext;simp;tauto,
      card_erase_of_mem (mem_sdiff.mpr ⟨hi,b⟩),(h.count S a).1,(h.count S a).2]
    exact ⟨rfl,rfl⟩
  · intro S hs T ht j hj
    have g := mem_filter.mp hs
    exact mem_erase.mpr ⟨fun e => g.2 (e ▸ (mem_sdiff.mp hj).1),
      h.agree S g.1 T (mem_filter.mp ht).1 hj⟩
  intro S hs j hj r hr
  obtain ⟨a,b⟩ := mem_filter.mp hs
  obtain ⟨e,f⟩ := mem_inter.mp hj
  obtain ⟨u,v⟩ := mem_sdiff.mp hr
  exact mem_filter.mpr ⟨h.closed S a j (mem_inter.mpr ⟨e,mem_of_mem_erase f⟩)
    r (mem_sdiff.mpr ⟨mem_of_mem_erase u,v⟩),
    fun m => (mem_insert.mp m).elim (mem_erase.mp u).1.symm (fun x => b (mem_of_mem_erase x))⟩

