module

public import PermR90P5Border.AxisCubic
public import PermR90P5Border.OrderRestriction

/-! The equality branch descends to one actual four-parent sub-batch. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Finset Module IsLocalRing Cubic Five

variable {F K : Type*} [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))
    [CharZero (ResidueField O)]

/-- The heavy branch gives the missing ten-dimensional bound by restricting
the algebra identity, without requiring the five-parent cubic itself to
have a squarefree presentation. -/
theorem exceptional_drop (h : FreeFactors K T) (he : Exceptional G I)
    (J : Finset (Fin 15)) (hj : J.card = 4) (hr : Regular G J)
    (q : Order.Fiber (X G I) →+* Order.Fiber (X G J))
    (hq : Function.Surjective q)
    (hg : ∀ p, q (Order.red (X G I) (Order.gen (X G I) p)) =
      Order.red (X G J) (Order.gen (X G J) p))
    (hm : Ideal.map q (Order.rad (X G I)) = Order.rad (X G J)) :
    hits T O 3 J = 0 := by
  obtain ⟨c,hc⟩ := he
  obtain ⟨z,hz,hs⟩ := hr
  apply four_zero G J z hz h hj hs
  intro i j hi hj'
  have hmem := form_rad G J z hz i hi
  rw [← hm] at hmem
  obtain ⟨u,hu,heq⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hmem
  have h₁ := hc u hu j hj'
  rw [bar_other G I c j c hj'] at h₁
  have h₂ := congrArg q h₁
  rw [map_mul,map_zero,heq,hg,← bar_other G J c j c hj',hz,ite_eq_left rfl] at h₂
  exact h₂

omit [CharZero (ResidueField O)] in
theorem transfer_five (h : FreeFactors K T) (hi : I.card = 5) (J : Finset (Fin 15))
    (hj : J.card = 4) (hj' : J ⊆ I) (hz : hits T O 3 J = 0) : hits T O 3 I ≤ 10 := by
  have h₁ := budget_eq (d := 3) T O h I (by omega) (by decide)
  have h₂ := budget_eq (d := 3) T O h J (by omega) (by decide)
  have h₃ := loss_mono T O 3 hj'
  rw [show Nat.choose 5 3 = 10 by decide] at h₁ h₂
  omega

theorem split_contradiction (h : FreeFactors K T) (A : IntegralTable T O)
    (hi : I.card = 5) (hy : hits T O 3 I ≤ 10) (hI : 10 ≤ loss T O 2 I)
    (hJ : 10 ≤ loss T O 2 Iᶜ) (hr : loss T O 2 Iᶜ = 10 → Regular G Iᶜ) : False := by
  have hj : Iᶜ.card = 10 := by simp [card_compl,hi]
  have h₁ := budget_eq (d := 2) T O h I (by omega) (by decide)
  have h₂ := budget_eq (d := 2) T O h Iᶜ (by omega) (by decide)
  rw [show Nat.choose 5 2 = 10 by decide] at h₁ h₂
  have h₃ : 100 ≤ hits T O 3 I + hits T O 2 Iᶜ :=
    complementary_hits T O 2 A isCompl_compl
  have h₄ : 100 ≤ hits T O 3 Iᶜ + hits T O 2 I :=
    complementary_hits T O 2 A isCompl_compl.symm
  have h₅ := ten_hits_le G Iᶜ h hj (hr (by omega))
  exact clash (by omega : 60 ≤ hits T O 3 Iᶜ) h₅

theorem five_hits_le (h : FreeFactors K T) (hi : I.card = 5)
    (hr : Regular G I ∨ Exceptional G I) (h4 : ∀ J ⊆ I, J.card = 4 → Regular G J) :
    hits T O 3 I ≤ 10 := by
  rcases hr with hr | he
  · exact regular_five G I h hi hr
  obtain ⟨J,hj',hj⟩ := exists_subset_card_eq (s := I) (by omega : 4 ≤ I.card)
  obtain ⟨q,hq,hg,hm⟩ := Order.subbatch (X G I) (X G J)
    (fun j => ⟨j.val,hj' j.property⟩) (fun _ _ => rfl)
  exact transfer_five I h hi J hj hj' (exceptional_drop G I h he J hj (h4 J hj' hj) q hq hg hm)

/-- The same physical partition and its actual complement end in the
existing 60 versus 50 contradiction. -/
theorem exclude (h : FreeFactors K T) (A : IntegralTable T O)
    (hi : I.card = 5) (hr : Regular G I ∨ Exceptional G I)
    (h4 : ∀ J ⊆ I, J.card = 4 → Regular G J)
    (hI : 10 ≤ loss T O 2 I) (hJ : 10 ≤ loss T O 2 Iᶜ)
    (hr10 : loss T O 2 Iᶜ = 10 → Regular G Iᶜ) : False :=
  split_contradiction G I h A hi (five_hits_le G I h hi hr h4) hI hJ hr10

end PermR90P5Border.Bridge.Axis

