module

public import PermR90P5Border.AllNBorderAndLifting
public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Data.Fin.Tuple.Sort

/-! Double shadows of actual families of subpermanent boards. -/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Expansion Five
open scoped FinsetFamily

namespace Shadow

/-- The last triples of the ten nonempty colex segments. -/
def lastTriple : Fin 10 → Finset (Fin 5) :=
  ![{0,1,2}, {0,1,3}, {0,2,3}, {1,2,3}, {0,1,4},
    {0,2,4}, {1,2,4}, {0,3,4}, {1,3,4}, {2,3,4}]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem colex_table : ∀ i : Fin 10, (lastTriple i).card = 3 ∧
    (Colex.initSeg (lastTriple i)).card = i.val + 1 ∧
    (∂ (Colex.initSeg (lastTriple i))).card = a (i.val + 1) := by
  decide +kernel

/-- One-axis sharp shadow, with no ordering hypothesis on the family. -/
theorem single (A : Finset (Level 5 2)) (B : Finset (Level 5 3))
    (h : ∀ b ∈ B, ∀ e : Level 5 2, e.val ⊆ b.val → e ∈ A) :
    B.card ≤ g A.card := by
  have hb : B.card ≤ 10 := (card_le_univ B).trans (by rw [level_size]; decide)
  apply (dual_capacity hb).mp
  let S := B.image Subtype.val
  have hS : S.card = B.card := card_image_of_injective _ Subtype.val_injective
  have hs : (S : Set (Finset (Fin 5))).Sized 3 := by
    intro s hs
    obtain ⟨b,_,rfl⟩ := mem_image.mp hs
    exact b.property
  have hu : (∂ S) ⊆ A.image Subtype.val := by
    intro e he
    obtain ⟨s,hs,hes,hse⟩ := mem_shadow_iff_exists_mem_card_add_one.mp he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨⟨e, ?_⟩, h b hb _ hes, rfl⟩
    have := b.property
    omega
  rcases Nat.eq_zero_or_pos B.card with hempty | hpos
  · simp [hempty, a]
  let i : Fin 10 := ⟨B.card - 1, by omega⟩
  have hi : i.val + 1 = B.card := Nat.sub_add_cancel hpos
  obtain ⟨hc,hd,he⟩ := colex_table i
  have hinit := Colex.isInitSeg_initSeg (s := lastTriple i)
  rw [hc] at hinit
  rw [← hi, ← he]
  exact (kruskal_katona hs (by rw [hd,hi,hS]) hinit).trans
    ((card_le_card hu).trans card_image_le)

def row {d : ℕ} (A : Finset (Boards 5 d)) (r : Level 5 d) :=
  univ.filter (fun c => (r,c) ∈ A)

theorem size {d : ℕ} (A : Finset (Boards 5 d)) :
    A.card = ∑ r, (row A r).card := by
  calc
    A.card = ∑ b : Boards 5 d, if b ∈ A then 1 else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [row, ← sum_filter, sum_const, smul_eq_mul, mul_one]

theorem decreasing {α : Type*} [Fintype α] (hc : Fintype.card α = 10) (w : α → ℕ) :
    ∃ e : Fin 10 ≃ α, Antitone (w ∘ e) := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨(Tuple.sortDesc (w ∘ e)).trans e, Tuple.antitone_sortDesc (w ∘ e)⟩

theorem threshold {α : Type*} [Fintype α] {w : α → ℕ} {e : Fin 10 ≃ α}
    (h : Antitone (w ∘ e)) (i : Fin 10) (t : ℕ) :
    i.val < (univ.filter (fun x => t ≤ w x)).card ↔ t ≤ w (e i) := by
  have he : (univ.filter (fun j => t ≤ (w ∘ e) j)).card =
      (univ.filter (fun x => t ≤ w x)).card :=
    card_equiv e (by simp)
  rw [← he]
  exact Tuple.lt_card_ge_iff_apply_ge_of_antitone h


def count {d : ℕ} (A : Finset (Boards 5 d)) (r : Level 5 d) := (row A r).card

/-- The i-th largest row of triples is bounded using the a(i)-th largest
row of pairs. The ranks are one-based in the formula, zero-based in Lean. -/
theorem ranked (A : Finset (Boards 5 2)) (B : Finset (Boards 5 3))
    (h : ∀ b ∈ B, ∀ a : Boards 5 2, a.1.val ⊆ b.1.val → a.2.val ⊆ b.2.val → a ∈ A)
    {e : Fin 10 ≃ Level 5 2} {f : Fin 10 ≃ Level 5 3}
    (he : Antitone (count A ∘ e)) (hf : Antitone (count B ∘ f))
    (i j : Fin 10) (hij : j.val + 1 = a (i.val + 1)) :
    count B (f i) ≤ g (count A (e j)) := by
  let t := count B (f i)
  let X := univ.filter (fun r => t ≤ g (count A r))
  let Y := univ.filter (fun r => t ≤ count B r)
  have hy : i.val + 1 ≤ Y.card := (threshold hf i t).mpr le_rfl
  have hxy : Y.card ≤ g X.card := by
    apply single
    intro r hr s hs
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hr).2.trans ?_⟩
    apply single (row A s) (row B r)
    intro c hc d hd
    exact mem_filter.mpr ⟨mem_univ _, h (r,c) (mem_filter.mp hc).2 (s,d) hs hd⟩
  have hx : j.val + 1 ≤ X.card := by
    rw [hij]
    exact (dual_capacity (by omega)).mpr (hy.trans hxy)
  exact (threshold (w := g ∘ count A) (e := e) (g_mono.comp_antitone he) j t).mp hx

theorem ten_total {d : ℕ} (A : Finset (Boards 5 d)) (e : Fin 10 ≃ Level 5 d) :
    A.card = count A (e 0) + count A (e 1) + count A (e 2) + count A (e 3) +
      count A (e 4) + count A (e 5) + count A (e 6) + count A (e 7) +
      count A (e 8) + count A (e 9) := by
  rw [size]
  change ∑ r, count A r = _
  rw [← Equiv.sum_comp e (count A)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero, Nat.add_assoc]
  rfl

end Shadow

open Shadow

/-- Double-axis shadow from the physical 2- and 3-boards to the existing
six-step certificate. Neither family has to be compressed or extremal. -/
theorem board_shadow (A : Finset (Boards 5 2)) (B : Finset (Boards 5 3))
    (h : ∀ b ∈ B, ∀ a : Boards 5 2, a.1.val ⊆ b.1.val → a.2.val ⊆ b.2.val → a ∈ A) :
    Five.FibreBound A.card B.card := by
  obtain ⟨e,he⟩ := decreasing (by rw [level_size]; decide) (count A)
  obtain ⟨f,hf⟩ := decreasing (by rw [level_size]; decide) (count B)
  have hb : count A (e 0) ≤ 10 := (card_le_univ (row A (e 0))).trans (by rw [level_size]; decide)
  refine fibres_of_sorted ?_ (ten_total A e).symm.le ?_
  · exact ⟨hb, he (by decide : (0 : Fin 10) ≤ 1), he (by decide : (1 : Fin 10) ≤ 2),
      he (by decide : (2 : Fin 10) ≤ 3), he (by decide : (3 : Fin 10) ≤ 4),
      he (by decide : (4 : Fin 10) ≤ 5), he (by decide : (5 : Fin 10) ≤ 6),
      he (by decide : (6 : Fin 10) ≤ 7), he (by decide : (7 : Fin 10) ≤ 8),
      he (by decide : (8 : Fin 10) ≤ 9)⟩
  · have H := ranked A B h he hf
    have h₀ := H 0 2 (by decide)
    have h₁ := H 1 4 (by decide)
    have h₂ := H 2 5 (by decide)
    have h₃ := H 3 5 (by decide)
    have h₄ := H 4 7 (by decide)
    have h₅ := H 5 8 (by decide)
    have h₆ := H 6 8 (by decide)
    have h₇ := H 7 9 (by decide)
    have h₈ := H 8 9 (by decide)
    have h₉ := H 9 9 (by decide)
    rw [ten_total B f]
    omega

end PermR90P5Border.Bridge
