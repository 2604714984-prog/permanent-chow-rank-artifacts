module

public import PermExit1P2.LexFailures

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

variable {X : Space K n 1}

def column (X : Space K n 1) (i : Fin n) : Module.Dual K X :=
  (LinearMap.proj ⟨{i},by simp⟩).comp X.subtype

def cols (X : Space K n 1) (S : Flags n) := span K (column X '' (↑S : Set (Fin n)))

def avgDefect (X : Space K n 1) (m : ℕ) := fixedMean univ (fun S => S.card-dim (cols X S)) m

def matchesRank (L : Parent K n) (X : Space K n 1) :=
  ∀ S, dim (slotSpan L S) = dim (cols X S)

theorem represent (X : Space K n 1) : ∃ L, matchesRank L X := by
  have a := layerCap X
  rw [Nat.choose_one_right] at a
  have c : finrank K X ≤ n := by unfold dim at a;exact_mod_cast a
  have b : finrank K (Module.Dual K X) ≤ finrank K (Fin n × Fin n → K) := by
    rw [Subspace.dual_finrank_eq,finrank_pi,Fintype.card_prod,Fintype.card_fin]
    rcases n with _|n
    · simpa using c
    exact c.trans (Nat.le_mul_of_pos_left _ (by omega))
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp b
  refine ⟨fun i => f (column X i),fun S => ?_⟩
  have e := (equivMapOfInjective f hf (cols X S)).finrank_eq
  rw [cols,map_span,Set.image_image] at e
  unfold dim slotSpan cols
  exact_mod_cast e.symm

theorem matchesRank.total (a : matchesRank L X) (m : ℕ) :
    totalMean L ∅ m=avgDefect X m := by
  unfold matchesRank at a
  simp [totalMean,avgDefect,nullity,a]

theorem matchesRank.direction (a : matchesRank L X) (h : L i ∉ slotSpan L R) :
    ∃ x ∈ X, Avoids x R ∧ site x i ≠ 0 := by
  have notin : column X i ∉ cols X R := by
    intro u
    have eq : cols X (insert i R) = cols X R := by
      rw [cols,coe_insert,Set.image_insert_eq,span_insert]
      exact sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr u)
    have g := (a (insert i R)).trans ((congrArg dim eq).trans (a R).symm)
    rw [spanInsert] at g
    have j := Submodule.eq_of_le_of_finrank_le
      (le_sup_right : slotSpan L R ≤ span K {L i} ⊔ slotSpan L R)
      (by unfold dim at g;exact_mod_cast g.le)
    exact h ((span_singleton_le_iff_mem _ _).mp (sup_eq_right.mp j.symm))
  by_contra! f
  apply notin
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W:=cols X R),mem_dualAnnihilator]
  intro x hx
  apply f x.val x.property
  intro j hj
  exact (mem_dualCoannihilator x).mp hx (column X j) (subset_span ⟨j,hj,rfl⟩)

