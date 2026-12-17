module

public import PermExit1P2.ReadTree

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

variable {n s : ℕ}

structure Cylinder (n s : ℕ) where
  ones : Flags n
  zeros : Flags n
  read : Finset (Fin n)
  hits : Finset (Fin n)
  flags : Disjoint ones zeros
  answers : hits ⊆ read
  count : hits.card ≤ s

namespace Cylinder

variable (c : Cylinder n s)

def freeFlags := (c.ones ∪ c.zeros)ᶜ
def unread := c.readᶜ
def left := s-c.hits.card
def patterns := c.unread.powersetCard c.left

def matchesSample (F W : Finset (Fin n)) :=
  c.ones ⊆ F ∧ Disjoint F c.zeros ∧ W ∩ c.read = c.hits ∧ W.card = s

theorem complete (F W : Finset (Fin n)) :
    c.matchesSample F W ↔ ∃ U ∈ c.freeFlags.powerset, ∃ V ∈ c.patterns,
      F = c.ones ∪ U ∧ W = c.hits ∪ V := by
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    refine ⟨F \ c.ones,mem_powerset.mpr ?_,W \ c.read,mem_powersetCard.mpr ⟨?_,?_⟩,?_,?_⟩
    · intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact mem_compl.mpr fun h => (mem_union.mp h).elim b (disjoint_left.mp hb a)
    · intro i hi
      exact mem_compl.mpr (mem_sdiff.mp hi).2
    · rw [card_sdiff,inter_comm, hc,hd];rfl
    · ext i; simp only [mem_union,mem_sdiff]; specialize @ha i; tauto
    · rw [← hc]; ext i; simp only [mem_union,mem_inter,mem_sdiff];tauto
  · rintro ⟨U,hu,V,hv,rfl,rfl⟩
    have a := mem_powerset.mp hu
    obtain ⟨b,d⟩ := mem_powersetCard.mp hv
    have g : Disjoint c.read V := disjoint_left.mpr fun _ hi hj => mem_compl.mp (b hj) hi
    refine ⟨subset_union_left, disjoint_left.mpr ?_,?_,?_⟩
    · intro i hi hj
      rcases mem_union.mp hi with h|h
      · exact disjoint_left.mp c.flags h hj
      · exact mem_compl.mp (a h) (mem_union_right _ hj)
    · ext i; simp only [mem_inter,mem_union]
      exact ⟨fun h => h.1.elim id (fun z => False.elim (disjoint_left.mp g h.2 z)),
        fun h => ⟨.inl h,c.answers h⟩⟩
    · rw [card_union_of_disjoint (Disjoint.mono_left c.answers g),d]
      exact Nat.add_sub_of_le c.count

def flagLaw (p : ℝ) (U : Flags n) := p^U.card*(1-p)^(c.freeFlags.card-U.card)
def mass (p : ℝ) := p^c.ones.card*(1-p)^c.zeros.card*
  (c.unread.card.choose c.left:ℝ)/n.choose s

def atom (p : ℝ) (U : Flags n) := bernWeight p (c.ones ∪ U) / n.choose s

theorem decompose (p : ℝ) {U : Flags n} (hu : U ∈ c.freeFlags.powerset) :
    c.atom p U = p^c.ones.card*(1-p)^c.zeros.card*c.flagLaw p U/n.choose s := by
  have d : Disjoint c.ones U := disjoint_left.mpr fun _ hi hj =>
    mem_compl.mp (mem_powerset.mp hu hj) (mem_union_left _ hi)
  have a := card_le_card (mem_powerset.mp hu)
  have b : c.freeFlags.card = n-(c.ones.card+c.zeros.card) := by
    rw [freeFlags,card_compl,card_union_of_disjoint c.flags,Fintype.card_fin]
  have e : c.ones.card+c.zeros.card ≤ n := by
    rw [← card_union_of_disjoint c.flags]
    simpa using card_le_univ (c.ones ∪ c.zeros)
  unfold atom bernWeight flagLaw
  rw [card_union_of_disjoint d,show n-(c.ones.card+U.card)=c.zeros.card+(c.freeFlags.card-U.card)
      by omega,pow_add,pow_add]
  ring

theorem cylinderMass (p : ℝ) :
    ∑ U ∈ c.freeFlags.powerset, ∑ _V ∈ c.patterns, c.atom p U = c.mass p := by
  have h : ∑ U ∈ c.freeFlags.powerset, c.flagLaw p U = 1 := by
    unfold flagLaw
    rw [sum_pow_mul_eq_add_pow,show p+(1-p) = 1 by ring,one_pow]
  calc
    _ = ∑ U ∈ c.freeFlags.powerset, c.mass p * c.flagLaw p U := by
      refine sum_congr rfl fun U hu => ?_
      rw [sum_const,patterns,card_powersetCard,nsmul_eq_mul,decompose c p hu,mass]
      ring
    _ = _ := by rw [← mul_sum,h,mul_one]

theorem conditional (p : ℝ) (hp : 0 < c.mass p)
    {U : Flags n} (hu : U ∈ c.freeFlags.powerset) :
    c.atom p U/c.mass p = c.flagLaw p U * (c.patterns.card:ℝ)⁻¹ := by
  have g : (c.patterns.card:ℝ) ≠ 0 := by
    rw [patterns,card_powersetCard]
    intro h
    rw [mass,h,mul_zero,zero_div] at hp
    exact (lt_irrefl _ hp)
  rw [div_eq_iff hp.ne',decompose c p hu]
  rw [patterns,card_powersetCard] at g ⊢
  unfold mass
  field_simp
end Cylinder

universe u
def historyCylinder {n s : ℕ} {K : Type u} [Field K] (v : Cursor K n s)
    (h : v.hits.card ≤ s) (forced : Finset (Fin n)) : Cylinder n s :=
  ⟨v.R \ forced, v.skips, v.R, v.hits, Disjoint.mono_left (sdiff_subset) v.disjoint,v.subset,h⟩
