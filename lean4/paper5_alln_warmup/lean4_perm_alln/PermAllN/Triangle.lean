module
public import PermAllN.Corners

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

theorem in_P {P : Finset (Cell n)} {x : Pair n} (h : x ∈ pairs P P) :
    x.1 ∈ P ∧ x.2 ∈ P := by
  classical
  exact mem_product.mp (mem_filter.mp h).1

theorem inside {P : Finset (Cell n)} {x : Pair n} (h : x ∈ pairs P P)
    (a : companion x.1 x.2 ∈ P) (b : companion x.2 x.1 ∈ P) : rect x ⊆ P := by
  rintro ⟨r,c⟩ hh
  simp [rect,rows,cols] at hh
  rcases hh with ⟨hr | hr,hc | hc⟩ <;> subst r <;> subst c
  · exact (in_P h).1
  · exact a
  · exact b
  · exact (in_P h).2

theorem no_flip {P : Finset (Cell n)} {x y : Pair n}
    (hx : x ∈ pairs P P) (hy : y ∈ pairs P P) (bx : ¬bad P x) (by' : ¬bad P y)
    (h : ¬(y.1.1 = y.2.1 ∨ y.1.2 = y.2.2))
    (he : (x.1 = companion y.1 y.2 ∧ x.2 = companion y.2 y.1) ∨
      (x.1 = companion y.2 y.1 ∧ x.2 = companion y.1 y.2)) : False := by
  have hf := crossFlip x y h he
  have hh : rect x ⊆ P ∧ rect y ⊆ P := by
    obtain ⟨xa,xb⟩ := in_P hx
    obtain ⟨ya,yb⟩ := in_P hy
    rcases he with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at xa <;> rw [b] at xb
    · exact ⟨inside hx (by rw [a,b]; exact ya) (by rw [a,b]; exact yb), inside hy xa xb⟩
    · exact ⟨inside hx (by rw [a,b]; exact yb) (by rw [a,b]; exact ya), inside hy xb xa⟩
  exact hf ⟨fun hx => (bx ⟨hx,hh.1⟩).elim,fun hy => (by' ⟨hy,hh.2⟩).elim⟩

theorem separate (n2 : 2 ≤ n) {P : Finset (Cell n)} {x y : Pair n}
    (hx : x ∈ pairs P P) (hy : y ∈ pairs P P) (bx : ¬bad P x) (by' : ¬bad P y)
    {u v : Cell n → K} (hu : precedes u x.1) (hv : precedes v x.2)
    (hw : pairWeight x ≤ pairWeight y)
    (hn : quadTest n2 u v (testQuad K n2 y.1 y.2) ≠ 0) : x = y := by
  rw [rectangleValue] at hn
  have key : u y.1 * v y.2 + u y.2 * v y.1 ≠ 0 := by
    intro hz
    rw [hz] at hn
    split at hn
    · exact hn (sub_self _)
    next h =>
      have hh := hw.trans_eq (exchangeWeight y.1 y.2).symm
      have e₁ : u (companion y.1 y.2) * v (companion y.2 y.1) = 0 := by
        by_contra he
        exact no_flip hx hy bx by' h (.inl (pairDetect hu hv _ _ hh he))
      have e₂ : u (companion y.2 y.1) * v (companion y.1 y.2) = 0 := by
        by_contra he
        exact no_flip hx hy bx by' h (.inr (pairDetect hu hv _ _ (hh.trans_eq (add_comm _ _)) he))
      simp [e₁,e₂] at hn
  apply uniquePair hx hy
  by_cases he : u y.1 * v y.2 = 0
  · rw [he,zero_add] at key
    exact .inr (pairDetect hu hv _ _ (hw.trans_eq (add_comm _ _)) key)
  exact .inl (pairDetect hu hv _ _ hw he)

set_option maxHeartbeats 800000 in
theorem test_bound (n2 : 2 ≤ n) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : ↥(ker (Board.polar K n 2)) →ₗ[K] V) (W : Forms K n)
    (h : ∀ q, F q = 0 → ∀ u ∈ W, ∀ v ∈ W, quadTest n2 u v q = 0)
    (P : Finset (Cell n)) (hP : P ⊆ leaders W) (hp : P.card ≤ 5) :
    P.card * P.card ≤ finrank K (LinearMap.range F) + 1 + P.card.choose 2 := by
  classical
  let R := (pairs P P).filter fun x => ¬bad P x
  have hl : ((pairs P P).filter (bad P)).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact bad_unique hp (mem_filter.mp hx).1 (mem_filter.mp hy).1
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hc : (pairs P P).card ≤ R.card + 1 := by
    have hh : ((pairs P P).filter (bad P)).card + R.card = (pairs P P).card :=
      card_filter_add_card_filter_not _
    omega
  have hm (i : R) := in_P (mem_filter.mp i.property).1
  choose u hu hp₁ using fun i : R => (lead_mem W _).mp (hP (hm i).1)
  choose v hv hp₂ using fun i : R => (lead_mem W _).mp (hP (hm i).2)
  have he : R.card ≤ finrank K (LinearMap.range F) := by
    rw [← Fintype.card_coe]
    refine triangular (K := K) (I := ↥R) (V := ↥(ker (Board.polar K n 2))) (W := V) (fun i : R => testQuad K n2 i.val.1 i.val.2) F
      (fun i => quadTest n2 (u i) (v i)) (fun i => pairWeight i.val)
      (fun q hq i => h q hq _ (hu i) _ (hv i))
      (fun i => mainDiagonal (x := i.val) n2 (hp₁ i) (hp₂ i)) ?_
    intro i j hij
    by_cases hw : pairWeight i.val ≤ pairWeight j.val
    · obtain ⟨a,b⟩ := mem_filter.mp i.property
      obtain ⟨c,d⟩ := mem_filter.mp j.property
      exact .inl (Subtype.ext (separate n2 a c b d (hp₁ i) (hp₂ i) hw hij))
    exact .inr (lt_of_not_ge hw)
  have := pairBoundCount P P
  omega

end Six
end PermAllN
