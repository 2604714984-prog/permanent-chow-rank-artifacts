module

public import PermExit1.F3Counts

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset

variable {K : Type*} [Field K] {n r : ℕ} {S : Finset (Cell n)}

def twinHeavy (S : Finset (Cell n)) (r : ℕ) : Prop :=
  ∃ o i j, i ≠ j ∧ 5*r ≤ (axisSet S o i).card ∧ 5*r ≤ (axisSet S o j).card

def crossSet (S : Finset (Cell n)) (i j : Fin n) :=
  axisSet S false i ∪ axisSet S true j

theorem thinAxis (h : ¬ twinHeavy S r) (o : Bool) (i j : Fin n) :
    ∃ a, ∃ D : Finset (Cell n), D.card ≤ 5*r ∧
      axisSet S o i ∪ axisSet S o j ⊆ axisSet S o a ∪ D := by
  by_cases e : i = j
  · subst j;exact ⟨i,∅,by simp,by simp⟩
  by_cases t : 5*r ≤ (axisSet S o i).card
  · exact ⟨i,axisSet S o j,le_of_not_ge (fun g ↦ h ⟨o,i,j,e,t,g⟩),Subset.rfl⟩
  exact ⟨j,axisSet S o i,le_of_not_ge t,by rw [union_comm]⟩

theorem cellsLeft (h : ¬ twinHeavy S r) (small : ∀ i j, 8*(crossSet S i j).card < 7*S.card)
    (hr : 512*r ≤ S.card) (x y : Cell n) :
    ∃ f : Fin r → Cell n, Function.Injective f ∧
      ∀ t, f t ∈ S ∧ ¬sameAxis x (f t) ∧ ¬sameAxis y (f t) := by
  obtain ⟨i,R,hR,sR⟩ := thinAxis h false x.1 y.1
  obtain ⟨j,C,hC,sC⟩ := thinAxis h true x.2 y.2
  let bad := crossSet S i j ∪ (R ∪ C)
  have bound : r ≤ (S \ bad).card := by
    have a := card_le_card_sdiff_add_card (s := S) (t := bad)
    have b : bad.card ≤ (crossSet S i j).card + (R.card + C.card) :=
      (card_union_le ..).trans (Nat.add_le_add_left (card_union_le ..) _)
    have := small i j
    omega
  obtain ⟨f,inj,hf⟩ := smallSample _ _ bound
  refine ⟨f,inj,?_⟩
  intro t
  obtain ⟨ht,hb⟩ := mem_sdiff.mp (hf t)
  have l : f t ∉ axisSet S false x.1 ∪ axisSet S false y.1 := by
    intro ht
    rcases mem_union.mp (sR ht) with w|w
    · exact hb (mem_union_left _ (mem_union_left _ w))
    · exact hb (mem_union_right _ (mem_union_left _ w))
  have g : f t ∉ axisSet S true x.2 ∪ axisSet S true y.2 := by
    intro ht
    rcases mem_union.mp (sC ht) with w|w
    · exact hb (mem_union_left _ (mem_union_right _ w))
    · exact hb (mem_union_right _ (mem_union_right _ w))
  simp [axisSet,ht] at l g
  exact ⟨ht,not_or.mpr ⟨Ne.symm l.1,Ne.symm g.1⟩,not_or.mpr ⟨Ne.symm l.2,Ne.symm g.2⟩⟩

theorem matchBound [CharZero K] (L : Parent K n) (n2 : 2 ≤ n) (hd : 3 ≤ n)
    (r : ℕ) (S : Finset (Cell n)) (hp : S = leaders (factorSpace L))
    (h : ¬ twinHeavy S r) (small : ∀ i j, 8*(crossSet S i j).card < 7*S.card)
    (hr : 512*r ≤ S.card) :
    r^3 ≤ finrank K (range (sourceRead L n2 3 hd)) * (3*3)^3 := by
  obtain ⟨f,fi,hf⟩ := smallSample S r (by omega)
  choose g gi hg using fun i ↦ cellsLeft h small hr (f i) (f i)
  choose u ui hu using fun i j ↦ cellsLeft h small hr (f i) (g i j)
  let b (x : Picks 3 r) : Fin 3 → Cell n :=
    ![f (x 0),g (x 0) (x 1),u (x 0) (x 1) (x 2)]
  have inj : Function.Injective b := by
    intro x y e
    have e₀ := fi (show f (x 0) = f (y 0) from congrFun e 0)
    have e₁ : g (x 0) (x 1) = g (y 0) (y 1) := congrFun e 1
    rw [e₀] at e₁
    have e' := gi _ e₁
    have e₂ : u (x 0) (x 1) (x 2) = u (y 0) (y 1) (y 2) := congrFun e 2
    rw [e₀,e'] at e₂
    funext i
    fin_cases i
    · exact e₀
    · exact e'
    · exact ui _ _ e₂
  have valid (x) : represented L n2 hd (b x) := by
    refine cubicRep n2 hd _ ?_ (distinctCells (hg _ _).2.1 (hu _ _ _).2.1 (hu _ _ _).2.2)
    intro j
    rw [← hp]
    fin_cases j
    · exact hf _
    · exact (hg _ _).1
    · exact (hu _ _ _).1
  simpa [Picks] using manyWords b inj valid

end PermExit1.F3
