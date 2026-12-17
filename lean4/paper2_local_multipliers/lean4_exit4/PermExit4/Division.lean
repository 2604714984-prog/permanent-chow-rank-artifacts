module
public import PermExit4.Ladder

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}
variable {A : Type*} {s : Finset A} {b : A → Finset J} {c : A → K}
  {x : Words J K}

/-- Products by the other equations, with coefficient degree strictly below d. -/
def other (b : A → Finset J) (c : A → K) (s : Finset A) (d : ℕ) :
    Submodule K (Words J K) where
  carrier := {x | ∃ g : A → Words J K, (∀ i ∈ s, g i ∈ low J K d) ∧
    ∑ i ∈ s, block (b i) (c i) (g i) = x}
  zero_mem' := ⟨fun _ => 0, fun _ _ => Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro _ _ ⟨g,h,rfl⟩ ⟨g',h',rfl⟩
    exact ⟨fun i => g i + g' i, fun i hi => Submodule.add_mem _ (h i hi) (h' i hi),
      by simp [sum_add_distrib]⟩
  smul_mem' := by
    rintro r _ ⟨g,h,rfl⟩
    exact ⟨fun i => r • g i, fun i hi => Submodule.smul_mem _ _ (h i hi),
      by simp [Finset.smul_sum]⟩

theorem other_map {L : Module.End K (Words J K)} {e : ℕ}
    (hc : ∀ i ∈ s, ∀ y, L (block (b i) (c i) y) = block (b i) (c i) (L y))
    (hf : ∀ y ∈ low J K d, L y ∈ low J K e)
    (h : x ∈ other b c s d) : L x ∈ other b c s e := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨fun i => L (g i), fun i hi => hf _ (hg i hi),
    by rw [map_sum]; exact sum_congr rfl fun i hi => (hc i hi _).symm⟩

variable (hd : ∀ i ∈ s, Disjoint B (b i))
include hd

theorem other_level (k : ℕ) (h : x ∈ other b c s d) :
    level B k x ∈ other b c s d :=
  other_map (fun i hi => level_comm (hd i hi) _ k) (fun _ => level_low B k) h

theorem other_down (h : x ∈ other b c s d) :
    down B x ∈ other b c s (d-1) :=
  other_map (fun i hi => down_comm (hd i hi) _) (fun _ => down_low B) h

theorem other_up (h : x ∈ other b c s d) :
    up B x ∈ other b c s (d+1) :=
  other_map (fun i hi => up_comm (hd i hi) _) (fun _ hy => by
    rw [up, LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => inc_low j hy) h

omit hd in
theorem high_zero (B : Finset J) (h : x ∈ low J K d) (hk : d ≤ k) :
    level B k x = 0 := by
  funext S
  rw [level_apply]
  split
  · rename_i e
    exact h S (hk.trans (e ▸ card_le_card (inter_subset_right (s₁ := B) (s₂ := S))))
  · rfl

theorem other_high (h : x ∈ other b c s d) (hk : d ≤ k) : level B k x = 0 := by
  obtain ⟨g,hg,rfl⟩ := h
  rw [map_sum]
  refine sum_eq_zero fun i hi => ?_
  rw [level_comm (hd i hi), high_zero B (hg i hi) hk, map_zero]

variable [CharZero K]

omit hd [Fintype J] [DecidableEq J] in
theorem cancel_nat {I : Submodule K (Words J K)} {t : ℕ} (ht : 0 < t)
    (h : (t : K) • x ∈ I) : x ∈ I := by
  simpa [smul_smul, Nat.cast_ne_zero.mpr ht.ne'] using I.smul_mem (t : K)⁻¹ h

/-- A descent inside the filtered quotient, avoiding any choice of a tensor basis. -/
theorem descend {t : ℕ} (ht : 0 < t) (hk : 2*k ≤ B.card)
    (hx : level B k x = x) (he : up B (down B x) + (t : K) • x ∈ other b c s d) :
    x ∈ other b c s d := by
  induction k generalizing t d x with
  | zero =>
    have hz := down_zero B x
    rw [hx] at hz
    rw [hz, map_zero, zero_add] at he
    exact cancel_nat ht he
  | succ k ih =>
    have hy := down_level B k x
    rw [hx] at hy
    have h' := other_down hd he
    have hl := ladder B k (down B x)
    rw [hy] at hl
    rw [map_add, hl, map_smul, add_assoc, ← add_smul] at h'
    have eq : (B.card : K) - 2 * k + t = ((B.card - 2*k + t : ℕ) : K) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
    rw [eq] at h'
    have hu := other_up hd (ih (by omega) (by omega) hy h')
    have hu' : up B (down B x) ∈ other b c s d := by
      by_cases h : d = 0
      · have y0 : down B x = 0 := by
          obtain ⟨g,hg,hg'⟩ := ih (by omega) (by omega) hy h'
          rw [← hg']
          refine sum_eq_zero fun i hi => ?_
          have z0 : g i = 0 := funext fun S => hg i hi S (by omega)
          rw [z0,map_zero]
        simp [y0]
      · rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hu
    exact cancel_nat ht (by simpa using (other b c s d).sub_mem he hu')

theorem raise_cancel (hk : 2*k < B.card) (hx : level B k x = x)
    (he : down B (up B x) ∈ other b c s d) : x ∈ other b c s d := by
  have hl := ladder B k x
  rw [hx] at hl
  rw [hl, show (B.card : K) - 2*k = ((B.card - 2*k : ℕ) : K) by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]] at he
  exact descend hd (by omega) hk.le hx he


omit hd [CharZero K] in
theorem other_mono {e : ℕ} (h : d ≤ e) : other b c s d ≤ other b c s e := by
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨g,fun i hi S hs => hg i hi S (h.trans hs),rfl⟩

omit hd [CharZero K] in
theorem sum_level (B : Finset J) (hx : x ∈ low J K d) :
    ∑ k ∈ range d, level B k x = x := by
  funext S
  rw [Finset.sum_apply]
  simp only [level_apply, sum_ite_eq, mem_range]
  split
  · rfl
  · rename_i h
    exact (hx S ((le_of_not_gt h).trans (card_le_card inter_subset_right))).symm

/-- Eliminate all levels below a prescribed top level. -/
theorem divide_below {a : K} {r : ℕ} (hr : 2*r ≤ B.card+1)
    (ht : level B r x ∈ other b c s (d-1))
    (he : ∀ k, level B (k+1) (block B a x) ∈ other b c s d)
    (hk : k ≤ r) : level B k x ∈ other b c s (d-1) := by
  induction hk using Nat.decreasingInduction with
  | self => exact ht
  | of_succ k h ih =>
    have h1 := he k
    rw [level_block] at h1
    have h2 := (other b c s d).smul_mem (((k+1 : ℕ) : K) - a)
      (other_mono (Nat.sub_le d 1) ih)
    have h3 := other_down hd (show up B (level B k x) ∈ other b c s d by
      simpa using (other b c s d).sub_mem h1 h2)
    exact raise_cancel hd (by omega) (level_idem _ _ _) h3

theorem divide_long {a : K} (hr : 2*d ≤ B.card+1) (hx : x ∈ low J K d)
    (he : ∀ k, level B (k+1) (block B a x) ∈ other b c s d) :
    x ∈ other b c s (d-1) := by
  rw [← sum_level B hx]
  exact Submodule.sum_mem _ fun k hk =>
    divide_below hd hr (by rw [high_zero B hx le_rfl]; exact Submodule.zero_mem _) he
      (mem_range.mp hk).le

omit hd in
theorem raise_injective (hk : 2*k < B.card) (hx : level B k x = x)
    (he : down B (up B x) = 0) : x = 0 := by
  have h : x ∈ other (fun _ : Unit => B) (fun _ => (0 : K)) ∅ 0 :=
    raise_cancel (by simp) hk hx (by rw [he]; exact Submodule.zero_mem _)
  obtain ⟨g,_,hg⟩ := h
  simpa using hg.symm


end PermExit4

