module

public import PermR90P5Border.ValuationArc
public import PermR90P5Border.ValuationLattice
public import PermR90P5Border.Polar

/-! Complementary batch inequalities on the same specialization of the full table. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Rank Expansion Finset Module IsLocalRing
variable {F : Type*} [Field F] {n m : ℕ}

def genericBatch (T : Table F n m) (d : ℕ) (I : Finset (Fin m)) :=
  Submodule.span F (Set.range (fun p : ↥I × Level n d => subprodVec (T.L p.1.val) p.2.val))

def batch (T : Table F n m) (O : ValuationSubring F) (d : ℕ) (I : Finset (Fin m)) :=
  special O (residue O) residue_surjective (genericBatch T d I)

def hits (T : Table F n m) (O : ValuationSubring F) (d : ℕ) (I : Finset (Fin m)) :=
  hit (batch T O d I) (polarW (ResidueField O) n d)

def loss (T : Table F n m) (O : ValuationSubring F) (d : ℕ) (I : Finset (Fin m)) :=
  leak (batch T O d I) (polarW (ResidueField O) n d)

variable (T : Table F n m) (O : ValuationSubring F) (d : ℕ) {I J : Finset (Fin m)}

theorem generic_mem {i : Fin m} (hi : i ∈ I) (s : Level n d) :
    subprodVec (T.L i) s.val ∈ genericBatch T d I :=
  Submodule.subset_span ⟨(⟨i,hi⟩,s), rfl⟩

theorem batch_mono (h : I ⊆ J) : batch T O d I ≤ batch T O d J := by
  apply special_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,s⟩,rfl⟩
  exact generic_mem T d (h i.property) s

theorem hits_mono (h : I ⊆ J) : hits T O d I ≤ hits T O d J :=
  hit_mono _ (batch_mono T O d h)

theorem loss_mono (h : I ⊆ J) : loss T O d I ≤ loss T O d J :=
  leak_mono _ (batch_mono T O d h)

theorem budget (I : Finset (Fin m)) :
    loss T O d I + hits T O d I = finrank F (genericBatch T d I) :=
  (leak_hit _ _).trans (finrank_special O (residue O) residue_surjective _)

theorem budget_le (I : Finset (Fin m)) :
    loss T O d I + hits T O d I ≤ I.card * n.choose d := by
  rw [budget]
  unfold genericBatch
  refine (finrank_range_le_card _).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, level_size]

theorem polarZ_le (k : Type*) [Field k] (n d : ℕ) :
    polarZ k n d ≤ polarW k n (n-d) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨r,c⟩,rfl⟩
  exact Submodule.subset_span ⟨(⟨r.valᶜ, by simp [card_compl, r.property]⟩,
    ⟨c.valᶜ, by simp [card_compl, c.property]⟩),rfl⟩

theorem complementary_hits (A : IntegralTable T O) (h : IsCompl I J) :
    (n.choose d)^2 ≤ hits T O (n-d) I + hits T O d J := by
  let k := ResidueField O
  rw [← finrank_polarW k]
  apply valuation_complementary O (residue O) residue_surjective I J h
    (fun t (s : Level n d) => subprodVec (T.L t) s.val)
    (fun t s => T.w t • subprodVec (T.L t) s.valᶜ)
    (polar d A.Q) (genericBatch T d J) _ (genericBatch T (n-d) I) _
    (fun _ ht s => generic_mem T d ht s) _ _ (polarTheta k n d) _
    (polar_ker k n d) ((polar_range k n d).trans (polarZ_le k n d))
  · intro t ht s
    exact Submodule.smul_mem _ _ (generic_mem T (n-d) ht
      ⟨s.valᶜ, by simp [card_compl, s.property]⟩)
  · intro i b
    exact (map_polar O.subtype d A.Q i b).trans (by rw [A.generic, polar_table]; rfl)
  · intro f b
    rw [polar_value]
    simp_rw [map_polar, A.closed]
    rfl

section Five
open Five
variable {L : Type*} [Field L] (U : Table L 5 15) (V : ValuationSubring L)
  (A : IntegralTable U V) {p q : ℕ} {B D : Finset (Fin 15)}

def cut (A : IntegralTable U V) (h : IsCompl B D) (b : B.card = p) (c : D.card = q) :
    Split p q where
  x := hits U V 2 B
  y := hits U V 3 B
  u := hits U V 2 D
  v := hits U V 3 D
  leftCap := by
    have h1 := budget_le U V 2 B
    rw [b, show Nat.choose 5 2 = 10 by decide] at h1
    omega
  rightCap := by
    have h1 := budget_le U V 2 D
    rw [c, show Nat.choose 5 2 = 10 by decide] at h1
    omega
  forward := complementary_hits U V 2 A h
  backward := complementary_hits U V 2 A h.symm

end Five
end PermR90P5Border.Bridge

