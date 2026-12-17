module
public import PermExit4.AffineHull

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  {m : ℕ} {P : V} {φ : Y → V}

variable {J : Type*} [Fintype J]
open Function

/-- Sum first in one coordinate, retaining the order of all other positions. -/
theorem sum_coordinate {G : Type*} [AddCommMonoid G] (i : Fin m)
    (f : (Fin m → J) → G) (g : (Fin m → J) → G)
    (h : ∀ y, ∑ j, f (update y i j) = ∑ j, g (update y i j)) :
    ∑ y, f y = ∑ y, g y := by
  let e := (Equiv.piSplitAt i (fun _ => J)).symm
  rw [← e.sum_comp f, ← e.sum_comp g, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun a _ => ?_
  cases isEmpty_or_nonempty J with
  | inl he => simp
  | inr he =>
    let y := e (he.some, a)
    have eq (j : J) : update y i j = e (j, a) := by
      funext k
      by_cases hk : k = i
      · subst k
        simp [e]
      · simp [hk, y, e]
    simpa only [eq] using h y

/-- Unnormalized weights on restrictions to a set of positions. -/
def Sampling (W : Finset (Fin m) → (Fin m → J) → K) (F : J → V) (P : V) :=
  (∀ y, W ∅ y = 1) ∧
  (∀ s i, i ∉ s → ∀ y j, W s (update y i j) = W s y) ∧
  (∀ s i, i ∉ s → ∀ y, ∑ j, W (insert i s) (update y i j) =
    ((m : K) - s.card) * W s y) ∧
  (∀ i y, ∑ j, W univ (update y i j) • residual F P (update y i j) = 0)

theorem sampling_mass [CharZero K] [Nonempty J] {W : Finset (Fin m) → (Fin m → J) → K}
    {F : J → V} (h : Sampling W F P) : ∑ y, W univ y = (m.factorial : K) := by
  let q : K := Fintype.card J
  have nq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have aux (s : Finset (Fin m)) :
      (∑ y, W s y) * ((m - s.card).factorial : K) = q ^ (m - s.card) * m.factorial := by
    induction s using Finset.induction_on with
    | empty => simp [h.1, q]
    | @insert i s hi ih =>
      have hl : s.card + 1 ≤ m := by
        simpa [hi] using card_le_univ (insert i s)
      let a : K := (m : K) - s.card
      have eq : ∑ y, q * W (insert i s) y = ∑ y, a * W s y := by
        apply sum_coordinate i
        intro y
        simp only [← mul_sum, h.2.2.1 s i hi, h.2.1 s i hi, sum_const, card_univ,
          nsmul_eq_mul]
        change q * (a * _) = a * (q * _)
        ring
      rw [← mul_sum, ← mul_sum] at eq
      rw [card_insert_of_notMem hi]
      let r := m - (s.card + 1)
      have hr : m - s.card = r + 1 := by unfold r; omega
      rw [hr, Nat.factorial_succ, Nat.cast_mul, pow_succ] at ih
      have ha : a = ((r + 1 : ℕ) : K) := by rw [← hr, Nat.cast_sub (by omega)]
      apply mul_left_cancel₀ nq
      rw [← mul_assoc, eq, ha]
      change _ * (r.factorial : K) = q * (q ^ r * _)
      linear_combination ih
  simpa using aux univ

open scoped Classical in
theorem push_sum {J T G : Type*} [Fintype J] [DecidableEq T] [AddCommGroup G] [Module K G]
    (f : J → T) (t : Finset J) (w : J → K) (hw : ∀ y, y ∉ t → w y = 0)
    (g : T → G) :
    ∑ z ∈ t.image f, (∑ y ∈ t with f y = z, w y) • g z = ∑ y, w y • g (f y) := by
  rw [← sum_subset (subset_univ t) (fun y _ hy => by simp [hw y hy]),
    ← sum_fiberwise_of_maps_to (g := f) (t := t.image f) (fun y hy => mem_image_of_mem f hy)]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_smul]
  exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

/-- Aggregation of equal tables, allowing weights of either sign. -/
theorem push_sampling [CharZero K] [Nonempty J] (x : J → Y)
    {W : Finset (Fin m) → (Fin m → J) → K} (h : Sampling W (φ ∘ x) P)
    (t : Finset (Fin m → J)) (ht : ∀ y, y ∉ t → W univ y = 0) :
    ∃ s μ, Balanced K φ P s μ ∧ s.card ≤ t.card ∧ ∀ z ∈ s, ∃ y ∈ t, x ∘ y = z := by
  classical
  let f := fun y : Fin m → J => x ∘ y
  let s := t.image f
  let w := fun y => (m.factorial : K)⁻¹ * W univ y
  let μ := fun z => ∑ y ∈ t with f y = z, w y
  have hw : ∀ y, y ∉ t → w y = 0 := fun y hy => by simp [w, ht y hy]
  refine ⟨s, μ, ⟨?_, ?_⟩, card_image_le, fun z hz => mem_image.mp hz⟩
  · have nz : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hp := push_sum f t w hw (fun _ => (1 : K))
    simp only [smul_eq_mul, mul_one] at hp
    exact hp.trans (by simp [w, ← mul_sum, sampling_mass h, nz])
  intro i a
  rw [sum_filter]
  let g := fun z => if Away i z a then residual φ P z else 0
  have he : ∑ z ∈ s, (if Away i z a then μ z • residual φ P z else 0) =
      ∑ z ∈ s, μ z • g z := sum_congr rfl fun z _ => by simp [g, smul_ite]
  refine he.trans ((push_sum f t w hw g).trans ?_)
  suffices ∑ y, w y • g (f y) = ∑ _ : Fin m → J, (0 : V) by simpa using this
  apply sum_coordinate i
  intro y
  have hi (j) : Away i (f (update y i j)) a ↔ Away i (f y) a := by
    unfold Away
    exact forall_congr' fun k => imp_congr_ctx Iff.rfl fun hk => by simp [f, hk]
  simp only [g, hi, w, mul_smul, sum_const_zero]
  by_cases ha : Away i (f y) a
  · simp only [ha, ite_true, ← Finset.smul_sum]
    exact (congrArg ((m.factorial : K)⁻¹ • ·) (h.2.2.2 i y)).trans (smul_zero _)
  · simp [ha]


theorem sampling_of_lift {W : Finset (Fin m) → (Fin m → J) → K} {F : J → V}
    (h0 : ∀ y, W ∅ y = 1)
    (h1 : ∀ s i, i ∉ s → ∀ y j, W s (update y i j) = W s y)
    (h : ∀ s i, i ∉ s → ∀ y, ∑ j, W (insert i s) (update y i j) • liftPoint K F j =
      W s y • (((m : K), P) - ∑ k ∈ s, liftPoint K F (y k))) :
    Sampling W F P := by
  have count (s i) (hi : i ∉ s) (y) := congrArg Prod.fst (h s i hi y)
  simp [Prod.fst_sum, liftPoint, mul_comm] at count
  refine ⟨h0, h1, fun s i hi y => by simpa [mul_comm] using count s i hi y, ?_⟩
  intro i y
  let t := univ.erase i
  have hi : i ∉ t := notMem_erase _ _
  have he : insert i t = univ := insert_erase (mem_univ _)
  have hc : (m : K) - t.card = 1 := by
    have ht := card_insert_of_notMem hi
    rw [he, card_univ, Fintype.card_fin] at ht
    exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using congrArg (Nat.cast (R := K)) ht)
  have co := count t i hi y
  have hv := congrArg Prod.snd (h t i hi y)
  rw [he] at hv co
  simp only [hc, mul_one] at co
  simp [Prod.snd_sum, liftPoint] at hv
  have er (j : J) : residual F P (update y i j) = F j - (P - ∑ k ∈ t, F (y k)) := by
    unfold residual
    rw [← sum_erase_add _ _ (mem_univ i), update_self]
    have et : ∑ k ∈ t, F (update y i j k) = ∑ k ∈ t, F (y k) :=
      sum_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]
    change ∑ k ∈ t, F (update y i j k) + _ - _ = _
    rw [et]
    abel
  simp_rw [er, smul_sub, sum_sub_distrib, ← sum_smul, co, hv]
  rw [smul_sub, sub_self]

def falling (c : K) (n : ℕ) := ∏ i ∈ range n, (c - i)

variable [DecidableEq J]

def colorWeight (c : J → K) (s : Finset (Fin m)) (y : Fin m → J) :=
  ∏ a, falling (c a) (s.filter fun i => y i = a).card

theorem repeated_pool {F : J → V} {c : J → K}
    (hc : ∑ j, c j • liftPoint K F j = ((m : K), P)) :
    Sampling (m := m) (colorWeight c) F P := by
  have eu (s : Finset (Fin m)) i (hi : i ∉ s) (y : Fin m → J) j a :
      s.filter (fun k => update y i j k = a) = s.filter (fun k => y k = a) := by
    exact filter_congr fun k hk => by rw [update_of_ne (show k ≠ i from fun e => hi (e ▸ hk))]
  apply sampling_of_lift
  · simp [colorWeight, falling]
  · intro s i hi y j
    simp only [colorWeight, eu s i hi]
  intro s i hi y
  let r := fun a => (s.filter fun k => y k = a).card
  have step (j : J) : colorWeight c (insert i s) (update y i j) =
      colorWeight c s y * (c j - r j) := by
    unfold colorWeight
    rw [← prod_erase_mul _ _ (mem_univ j), ← prod_erase_mul univ
      (fun a => falling (c a) (s.filter fun k => y k = a).card) (mem_univ j), mul_assoc]
    congr 1
    · refine prod_congr rfl fun a ha => ?_
      simp [filter_insert, eu s i hi, (mem_erase.mp ha).1.symm]
    · simp [filter_insert, eu s i hi, card_insert_of_notMem (show i ∉ s.filter
        (fun k => y k = j) from fun h => hi (mem_filter.mp h).1), falling, prod_range_succ, r]
  simp_rw [step, mul_smul, ← Finset.smul_sum]
  simp_rw [sub_smul, sum_sub_distrib, hc]
  have hsum : ∑ j, (r j : K) • liftPoint K F j = ∑ k ∈ s, liftPoint K F (y k) := by
    rw [← sum_fiberwise s y]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.cast_smul_eq_nsmul, ← show (s.filter fun k => y k = j).card • liftPoint K F j =
      r j • liftPoint K F j from rfl, ← sum_const]
    exact sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]
  rw [hsum]

end PermExit4

