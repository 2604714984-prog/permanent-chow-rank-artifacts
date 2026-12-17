module

public import PermExit1P2.LexExtend

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

def incidence (r : History n) (Y : Space K n s) (i : Fin n) :=
  ∑ S ∈ Swap.all n s, if i ∈ S then mark r Y S else 0

def extra (r : History n) (Y : Space K n s) (i : Fin n) :=
  dim (piece Y i true) - incidence r Y i

def misses (r : History n) (Y : Space K n s) (Z : Space K n (s+1)) (i : Fin n) :=
  ∑ S ∈ Swap.all n s, if i ∈ S then 0 else max (mark r Y S-mark r Z (insert i S)) 0

theorem markOrder {Z : Space K n s} (h : lead r Y S → lead r Z S) :
    mark r Y S ≤ mark r Z S := by
  by_cases a : lead r Y S
  · rw [markOne a,markOne (h a)]
  rw [markZero a]
  rcases binary r Z S with m|m <;> simp [m]

theorem extraPos (h : Supported R P Y) (e : R ∪ r.toFinset=univ) (i : Fin n) :
    0 ≤ extra r Y i := by
  rw [extra,sub_nonneg,← mass r (supportYes h i true) e]
  exact sum_le_sum fun S _ => by
    split
    · next g => exact markOrder (leadImage i g)
    · rcases binary r (piece Y i true) S with m|m <;> simp [m]

theorem extraNo (h : Supported R P Y) (e : R ∪ r.toFinset=univ) (i : Fin n) :
    (∑ S ∈ Swap.all n s, if i ∈ S then 0 else mark r Y S-mark r (piece Y i false) S) =
    extra r Y i := by
  have g : ∀ S, (if i ∈ S then 0 else mark r Y S-mark r (piece Y i false) S) =
      mark r Y S-(if i ∈ S then mark r Y S else 0)-mark r (piece Y i false) S := by
    intro S
    split
    · next a =>
      have d : ¬lead r (piece Y i false) S := fun l => by have := pieceBit l;simp [bit,a] at this
      simp [markZero d]
    simp
  simp only [g,sum_sub_distrib,extra,incidence]
  have a := mass r h e
  have b := mass r (supportYes h i false) e
  unfold Swap.volume at a b
  linarith only [a,b,pieceSplit Y i]

theorem transferSum (F : Flags n → ℝ) (s : ℕ) (i : Fin n) :
    (∑ S ∈ Swap.all n s, if i ∈ S then 0 else F (insert i S)) =
      ∑ T ∈ Swap.all n (s+1), if i ∈ T then F T else 0 := by
  rw [← sum_filter]
  conv_lhs => arg 2;ext S;rw [← ite_not]
  rw [← sum_filter]
  refine sum_bij' (fun S _ => insert i S) (fun T _ => T.erase i) ?_ ?_ ?_ ?_ ?_
  · intro S h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Swap.memAll.mpr (by rw [card_insert_of_notMem v,Swap.memAll.mp u]),
      mem_insert_self _ _⟩
  · intro T h
    obtain ⟨u,v⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨Swap.memAll.mpr (by rw [card_erase_of_mem v,Swap.memAll.mp u];omega),
      notMem_erase _ _⟩
  · exact fun _ h => erase_insert (mem_filter.mp h).2
  · exact fun _ h => insert_erase (mem_filter.mp h).2
  intros;rfl

theorem extraYes {Z : Space K n (s+1)} (h : Supported R P Z) (e : R ∪ r.toFinset=univ)
    (i : Fin n) :
    (∑ S ∈ Swap.all n s, if i ∈ S then 0 else mark r (piece Z i true) (insert i S)-
      mark r Z (insert i S)) = extra r Z i := by
  rw [transferSum (fun T => mark r (piece Z i true) T-mark r Z T)]
  rw [extra,← mass r (supportYes h i true) e,Swap.volume,incidence,← sum_sub_distrib]
  refine sum_congr rfl fun S _ => ?_
  split
  · rfl
  next a =>
    have d : ¬lead r (piece Z i true) S := fun l => by have := pieceBit l;simp [bit,a] at this
    simp [markZero d]

