module
public import PermExit4.Move
public import PermExit4.RepeatedPool

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K V Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  {m : ℕ} {P : V} {φ : Y → V}

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A]

/-- Convert all lifted coordinates back before performing any deletion. -/
theorem vector_moments {u : J → A → K} {c : A → K} {d : ℕ}
    (h : Moments u c d) (b : A → V) :
    ∃ L : Finset J → K, L ∅ = 1 ∧ ∀ S : Finset J, S.card < d →
      ∑ j, L (insert j S) • (∑ a, u j a • b a) = L S • ∑ a, c a • b a := by
  obtain ⟨L,hL,h⟩ := h
  refine ⟨fun S => L (z K S), hL, fun S hS => ?_⟩
  have e (a : A) := h a S hS
  simp only [eq_apply,pick_z,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at e
  simp only [Finset.smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_smul, sum_congr (s₂ := univ) rfl (fun j _ => mul_comm (L (z K (insert j S))) (u j a)),
    e, mul_comm]

def distinctWeight (L : Finset J → K) (s : Finset (Fin m)) (y : Fin m → J) :=
  if (s.image y).card = s.card then L (s.image y) else 0

theorem distinct_sampling {L : Finset J → K} {F : J → V}
    (h0 : L ∅ = 1) (h : ∀ S : Finset J, S.card < m →
      ∑ j, L (insert j S) • liftPoint K F j = L S • ((m : K),P)) :
    Sampling (m := m) (distinctWeight L) F P := by
  have e (s : Finset (Fin m)) i (hi : i ∉ s) (y : Fin m → J) (j : J) :
        s.image (Function.update y i j) = s.image y :=
      image_congr fun k hk => Function.update_of_ne (show k ≠ i from fun eq => hi (eq ▸ hk)) _ _
  apply sampling_of_lift
  · simp [distinctWeight,h0]
  · intro s i hi y j
    simp only [distinctWeight,e s i hi]
  intro s i hi y
  let T := s.image y
  have ht : T.card ≤ s.card := card_image_le
  have hs : s.card < m := by simpa [hi] using card_le_univ (insert i s)
  simp only [distinctWeight, image_insert, Function.update_self, e s i hi, card_insert_of_notMem hi]
  by_cases he : T.card = s.card
  · have h1 := h T (by omega)
    rw [← sum_sdiff (subset_univ T)] at h1
    have h2 : ∑ j ∈ T, L (insert j T) • liftPoint K F j =
        L T • ∑ k ∈ s, liftPoint K F (y k) := by
      rw [Finset.smul_sum, show T = s.image y from rfl, sum_image (card_image_iff.mp he)]
      exact sum_congr rfl fun k hk => by rw [insert_eq_of_mem (mem_image_of_mem y hk)]
    rw [h2] at h1
    change ∑ j, (if (insert j T).card = s.card + 1 then L (insert j T) else 0) • _ =
      (if T.card = s.card then L T else 0) • _
    rw [ite_eq_left he, smul_sub, ← eq_sub_of_add_eq h1]
    refine Eq.trans (sum_subset (subset_univ (univ \ T)) ?_).symm ?_
    · intro j _ hj
      have hj' : j ∈ T := by simpa using hj
      simp [insert_eq_of_mem hj',he]
    · exact sum_congr rfl fun j hj => by simp [card_insert_of_notMem (mem_sdiff.mp hj).2, he]
  · have h1 (j : J) : (insert j T).card ≠ s.card + 1 := by
      have := card_insert_le j T
      omega
    change ∑ j, (if (insert j T).card = s.card + 1 then L (insert j T) else 0) • _ =
      (if T.card = s.card then L T else 0) • _
    simp [h1,he]

theorem ordered_measure [CharZero K] [Nonempty J]
    {x : J → Y} {U : Set (Fin m → Y)} (hU : ∀ e : Fin m ↪ J, x ∘ e ∈ U)
    {L : Finset J → K} (h0 : L ∅ = 1) (h : ∀ S : Finset J, S.card < m →
      ∑ j, L (insert j S) • liftPoint K (φ ∘ x) j = L S • ((m : K),P)) :
    ∃ s μ, Balanced K φ P s μ ∧ s.card ≤ (Fintype.card J).descFactorial m ∧
      ∀ y ∈ s, y ∈ U := by
  classical
  let t := univ.image (fun e : Fin m ↪ J => (e : Fin m → J))
  have ht (y : Fin m → J) (hy : y ∉ t) : distinctWeight L univ y = 0 := by
    unfold distinctWeight
    split
    · rename_i he
      have hi : Function.Injective y := Set.injOn_univ.mp (by simpa using card_image_iff.mp he)
      exact (hy (mem_image.mpr ⟨⟨y,hi⟩,mem_univ _,rfl⟩)).elim
    · rfl
  obtain ⟨s,μ,hs,hc,hm⟩ := push_sampling x (φ := φ) (distinct_sampling h0 h) t ht
  refine ⟨s,μ,hs,hc.trans ?_,fun y hy => ?_⟩
  · simpa [Fintype.card_embedding_eq] using
      (card_image_le (s := univ) (f := fun e : Fin m ↪ J => (e : Fin m → J)))
  · obtain ⟨v,hv,rfl⟩ := hm y hy
    obtain ⟨e,_,rfl⟩ := mem_image.mp hv
    exact hU e

end PermExit4

