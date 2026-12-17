module
public import PermPaper4Barriers.SmithLattice

noncomputable section
open Module IsLocalRing
namespace PermPaper4Barriers.Smith
@[expose] public section

variable {ι κ K : Type} [Field K] [Fintype ι]

def z (W : Submodule K (ι → K)) := finrank K W

def c (P : Matrix κ ι K) (W : Submodule K (ι → K)) :=
  finrank K (W ⊓ LinearMap.ker P.mulVecLin : Submodule K (ι → K))

def k (P : Matrix κ ι K) (W : Submodule K (ι → K)) :=
  finrank K (W.map P.mulVecLin)

theorem rank_sum (P : Matrix κ ι K) (W : Submodule K (ι → K)) : k P W + c P W = z W := by
  have h := (P.mulVecLin.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← W.finrank_map_subtype_eq,
    Submodule.map_comap_eq,Submodule.range_subtype] at h
  exact h

theorem k_eq (P : Matrix κ ι K) (W : Submodule K (ι → K)) :
    k P W = z W - c P W := (Nat.eq_sub_of_add_eq (rank_sum P W))

variable {R L : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field L]
  [Algebra R L] [IsFractionRing R L] [Fintype κ]

def projected (P : Matrix κ ι R) (V : Submodule L (ι → L)) :=
  (lattice R V).map P.mulVecLin

def tau (P : Matrix κ ι R) (V : Submodule L (ι → L)) :=
  nonunits (smith (projected P V)).2

theorem nonunit_iff_dvd (t : R) (ht : Ideal.span {t} = maximalIdeal R) (a : R) :
    ¬ IsUnit a ↔ t ∣ a := by
  rw [← Ideal.mem_span_singleton,ht,mem_maximalIdeal]
  rfl

/-- For any diagonal presentation of the projected image lattice, exactly its
nonunit diagonal entries disappear upon reduction. -/
theorem jump_smith (P : Matrix κ ι R) (V : Submodule L (ι → L))
    {n : ℕ} (s : Basis.SmithNormalForm (projected P V) κ n) :
    k (P.map (algebraMap R L)) V = n ∧
    k (P.map (residue R)) (flat R V) + nonunits s = n := by
  have hL := generic_rank s L
  have hR := residue_rank s
  unfold projected at hL hR
  rw [change_projection,recover] at hL
  rw [change_projection] at hR
  exact ⟨hL,hR⟩

/-- Theorem 6 in free coordinates. The spaces and kernels are genuine subspaces of
the ambient vector spaces, and tau is counted in the PID normal form. -/
theorem jump (P : Matrix κ ι R) (V : Submodule L (ι → L)) :
    z (flat R V) = z V ∧
    c (P.map (residue R)) (flat R V) = c (P.map (algebraMap R L)) V + tau P V ∧
    k (P.map (residue R)) (flat R V) + tau P V = k (P.map (algebraMap R L)) V := by
  have hz : z (flat R V) = z V := flat_rank R V
  have hk : k (P.map (residue R)) (flat R V) + tau P V =
      k (P.map (algebraMap R L)) V := by
    obtain ⟨hL,hR⟩ := jump_smith P V (smith (projected P V)).2
    exact hR.trans hL.symm
  have eL := rank_sum (P.map (algebraMap R L)) V
  have eR := rank_sum (P.map (residue R)) (flat R V)
  exact ⟨hz,by omega,hk⟩

theorem tau_bot (P : Matrix κ ι R) : tau P (⊥ : Submodule L (ι → L)) = 0 := by
  have h := (jump P (⊥ : Submodule L (ι → L))).2.2
  have he : k (P.map (algebraMap R L)) ⊥ = 0 := by
    unfold k
    rw [Submodule.map_bot,finrank_bot]
  omega

/-- Signed differences are used because the number of elementary divisors
lost under reduction need not increase when the batch grows. -/
def diff {α : Type} (f : α → ℕ) (A B : α) : ℤ := (f B : ℤ) - f A

theorem increments (P : Matrix κ ι R) (A B : Submodule L (ι → L)) :
    diff z (flat R A) (flat R B) = diff z A B ∧
    diff (c (P.map (residue R))) (flat R A) (flat R B) =
      diff (c (P.map (algebraMap R L))) A B + diff (tau P) A B ∧
    diff (k (P.map (residue R))) (flat R A) (flat R B) =
      diff (k (P.map (algebraMap R L))) A B - diff (tau P) A B := by
  obtain ⟨ha,hc,hk⟩ := jump P A
  obtain ⟨hb,hc',hk'⟩ := jump P B
  unfold diff
  omega

/-- This applies equally to the forward and reverse prefixes. -/
theorem prefix_iff (P : Matrix κ ι R) (V : ℕ → Submodule L (ι → L)) (h0 : V 0 = ⊥) (m : ℕ) :
    (∀ i < m,
      diff (c (P.map (residue R))) (flat R (V i)) (flat R (V (i+1))) =
        diff (c (P.map (algebraMap R L))) (V i) (V (i+1)) ∧
      diff (k (P.map (residue R))) (flat R (V i)) (flat R (V (i+1))) =
        diff (k (P.map (algebraMap R L))) (V i) (V (i+1))) ↔
    ∀ i ≤ m, tau P (V i) = 0 := by
  constructor
  · intro h i hi
    induction i with
    | zero => rw [h0,tau_bot]
    | succ i ih =>
      have he := (increments P (V i) (V (i+1))).2.1
      rw [(h i hi).1] at he
      specialize ih (by omega)
      unfold diff at he
      omega
  intro h i hi
  obtain ⟨_,hc,hk⟩ := increments P (V i) (V (i+1))
  have hz : diff (tau P) (V i) (V (i+1)) = 0 := by
    simp [diff,h i hi.le,h (i+1) hi]
  rw [hz,add_zero] at hc
  rw [hz,sub_zero] at hk
  exact ⟨hc,hk⟩

end
end PermPaper4Barriers.Smith
