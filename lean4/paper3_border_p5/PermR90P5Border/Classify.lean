module

public import PermR90P5Border.AxisEquality
public import PermR90P5Border.AxisConstants
public import PermR90P5Border.AxisRepeat
public import PermR90P5Border.AxisTwist
public import PermR90P5Border.OrderGrading
public import PermR90P5Border.AxisDescent
public import PermR90P5Border.ChosenAxis

/-! The low-leakage classification on the actual family of graphs.
The four-parent and complementary ten-parent cases are regular.
Only the five-parent case can saturate the constant-term bound. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Module IsLocalRing Finset Cubic

section Cases
variable {F K : Type*} [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

local notation "κ" => ResidueField O
local notation "A" => Order.Fiber (X G I)
local notation "𝔪" => Order.rad (X G I)
local notation "ξ" => (fun i => Order.red (X G I) (Order.gen (X G I) i))

structure Conditions : Prop where
  pure : PureSplit T O I swap a
  first : ∀ f : Dual κ A, ∃ g : Dual κ A, (∀ u ∈ 𝔪^2, g u = 0) ∧ ∀ i, g (ξ i) = f (ξ i)
  second : ∀ f : Dual κ A, ∃ g : Dual κ A, (∀ u ∈ 𝔪^3, g u = 0) ∧
    ∀ i j, g (ξ i * ξ j) = f (ξ i * ξ j)
  tangent : ∃ r, r ≠ a ∧ ∃ (f : Dual κ A) (c : κ), c ≠ 0 ∧ (∀ u ∈ 𝔪^2, f u = 0) ∧
    ∀ b j, f (bar G I j (cell swap r b)) = if b = j then c else 0

variable [CharZero F] [CharZero (ResidueField O)]

/-- Uniformity needs seven constants. Missing this threshold forces five
points and equality in the saturated pullback estimate. -/
theorem classify (h : FreeFactors K T) (hG : Conditions G I)
    (size : I.card = 4 ∨ I.card = 5 ∨ I.card = 10)
    (hl : loss T O 2 I ≤ 11) (h10 : I.card = 10 → loss T O 2 I ≤ 10) :
    Regular G I ∨ (I.card = 5 ∧ Exceptional G I) := by
  have hn : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hn
  let s := separated G I h
  obtain ⟨ε,h1,hker,hε⟩ := Order.augmentation (X G I)
    (fun z t => (G t.val).vanish z.1 z.2) ⟨i,hi⟩
  have hs := S_lower G I h ⟨i,hi⟩
  have hu := S_upper T O I swap a
  have hc := count_constants G I s ε h h1
  have hfull (eq : finrank κ (S T O I swap a) = 10) :
      10 ≤ finrank κ (Band.constants (C G I s) ε) := by
    rw [eq] at hc
    omega
  by_cases hb : 7 ≤ finrank κ (Band.constants (C G I s) ε)
  · exact Or.inl (mixed_uniform G I _ hs hl hb hfull hG.first hG.second hG.tangent
      (mixed_rank G I s ε hG.pure hε) (square_rank G I s hG.pure ε hε)).1
  · have he : finrank κ (S T O I swap a) = 11 := by omega
    rw [he] at hc
    have hi5 : I.card = 5 := by omega
    exact Or.inr ⟨hi5,exceptional G I s hG.pure he hl
      (equality_constants G I s ε h h1 hker hi5 he (by omega))⟩

theorem axis_contradiction (h : FreeFactors K T) (D : IntegralTable T O)
    (hG : ∀ J : Finset (Fin 15), 2 ≤ J.card → Conditions G J) : False := by
  obtain ⟨B,hb,hl⟩ := low_five T O h D
  have hbc : Bᶜ.card = 10 := by simp [card_compl,hb]
  have floor (J : Finset (Fin 15)) (hj : 0 < J.card) : 10 ≤ loss T O 2 J :=
    (S_lower G J h (card_pos.mp hj)).trans (S_upper T O J swap a)
  refine Axis.exclude G B h D hb ?_ ?_ (floor B (by omega)) (floor Bᶜ (by omega)) ?_
  · exact (classify G B h (hG B (by omega)) (by omega) hl (by omega)).imp_right And.right
  · intro J hj hj4
    have hh := (loss_mono T O 2 hj).trans hl
    exact (classify G J h (hG J (by omega)) (by omega) hh (by omega)).resolve_right
      (fun hx => (by omega : J.card ≠ 5) hx.1)
  · intro he
    exact (classify G Bᶜ h (hG _ (by omega)) (by omega) (by omega) (by omega)).resolve_right
      (fun hx => (by omega : Bᶜ.card ≠ 5) hx.1)
end Cases

section Translate
variable {F K L : Type*} [Field F] [Field K] [Field L] {T : Table F 5 15}
    {O : ValuationSubring F} {swap : Bool} {a : Fin 5}
    (p : SlowParameter O (residue O) L) (G : ∀ i, PlaneGraph T O i (U swap a))

theorem translated_conditions [CharZero (ResidueField p.ring)]
    (h : FreeFactors K (twisted p T swap a))
    (hu : ∀ i j, i ≠ j → ∃ D : GraphDelta (G i) (G j), ∃ S, Sieve.Uniform (U swap a) S D.red)
    (I : Finset (Fin 15)) (hi : 2 ≤ I.card) :
    Conditions (twistedGraphs p G) I := by
  let X₀ := fun z i => (X G I z i : F)
  have hs := separated (twistedGraphs p G) I h
  have ht := twisted_entries p G I
  refine ⟨twist_split p _ _ T I swap a (transverse_weight swap a), ?_, ?_,
    twisted_tangent p G hu I hi⟩
  · intro f
    obtain ⟨g,he,hz⟩ := Order.grade_one p X₀ _ hs ht f
    exact ⟨g,hz,he⟩
  · intro f
    obtain ⟨g,he,hz⟩ := Order.grade_two p X₀ _ hs ht f
    exact ⟨g,hz,he⟩

/-- One last transverse translation grades every subbatch simultaneously.
The complementary inequalities and cubic bounds below all use this translation. -/
theorem no_uniform_family [CharZero F] [CharZero (ResidueField O)]
    (h : FreeFactors K T) (D : IntegralTable T O)
    (hu : ∀ i j, i ≠ j → ∃ d : GraphDelta (G i) (G j), ∃ S, Sieve.Uniform (U swap a) S d.red) :
    False := by
  obtain ⟨q,hq,ht⟩ := slowParameter_explicit O (residue O) residue_surjective
  let E := FractionRing (Polynomial F)
  have : CharZero (ResidueField q.ring) := field_charZero q.res
  have : CharZero E := field_charZero q.incl
  have hf : FreeFactors K (twisted q T swap a) := by
    apply free_scale T h _ _ (IsFractionRing.injective (Polynomial F) E)
      (cellWeight (transverse swap a).1 (transverse swap a).2)
    intro i j g
    simp only [twisted,SlowParameter.twist,SlowParameter.scale,hq,ht,RingHom.comp_apply]
    rfl
  obtain ⟨D'⟩ := q.integral_twist (transverse swap a).1 (transverse swap a).2 D
  exact axis_contradiction (twistedGraphs q G) hf D' (translated_conditions q G hf hu)

end Translate
end PermR90P5Border.Bridge.Axis

