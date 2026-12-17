module

public import PermExit1P2.TallOrder

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

variable [CharZero K] {I : P2BridgeInterface K n}

def pairs {j : ℕ} (C : Word n j) (d' s' : ℕ) :=
  univ.filter fun p : Word n d' × Word n s' => Disjoint p.1.val p.2.val ∧ p.1.val ∪ p.2.val = C.val

def Product (I : P2BridgeInterface K n) :=
  ∀ d s (x : Layer K n d) (y : Layer K n s) (C : Word n (s+d)),
    I.mul d s x y C = ∑ p ∈ pairs C d s, x p.1*y p.2

omit [CharZero K] in
theorem addBound {A B C E : Flags n} (hd : Disjoint A B) (he : Disjoint C E)
    (a : key ξ A ≤ key ξ C) (b : key ξ B ≤ key ξ E) :
    key ξ (A ∪ B) ≤ key ξ (C ∪ E) ∧ (A ∪ B = C ∪ E → A=C ∧ B=E) := by
  have q : key ξ (A ∪ B) < key ξ (C ∪ E) ∨ A=C ∧ B=E := by
    rw [keyUnion ξ hd,keyUnion ξ he]
    rcases a.eq_or_lt with h|h <;> rcases b.eq_or_lt with k|k
    · exact Or.inr ⟨keyInj ξ h,keyInj ξ k⟩
    · left;rw [h,add_comm,add_comm (key ξ C)];exact keyStrict k _
    · left;rw [k];exact keyStrict h _
    · left
      refine (keyStrict h _).trans ?_
      rw [add_comm,add_comm (key ξ C)]
      exact keyStrict k _
  rcases q with q|⟨rfl,rfl⟩
  · exact ⟨q.le,fun e => (q.ne (congrArg _ e)).elim⟩
  exact ⟨le_rfl,fun _ => ⟨rfl,rfl⟩⟩

theorem firstMul (law : Product I) {V : Space K n d} {W : Space K n s}
    {A : Word n d} {B : Word n s} (a : first V U ξ A) (b : first W U ξ B)
    (h : Disjoint A.val B.val) :
    first (map₂ (I.mul d s) V W) U ξ
      ⟨A.val ∪ B.val,by rw [card_union_of_disjoint h,A.property,B.property,add_comm]⟩ := by
  obtain ⟨ha,x,hx,nx,l⟩ := a
  obtain ⟨hb,y,hy,ny,k⟩ := b
  have aux {C : Word n (s+d)} (hc : C.val ⊆ U) (p : Word n d × Word n s)
      (hp : p ∈ pairs C d s) (hz : x p.1*y p.2 ≠ 0) :
      key ξ C.val ≤ key ξ (A.val ∪ B.val) ∧ (C.val = A.val ∪ B.val → p = (A,B)) := by
    obtain ⟨g,e⟩ := (mem_filter.mp hp).2
    rw [← e] at hc ⊢
    have z := addBound g h (l _ (subset_union_left.trans hc) (left_ne_zero_of_mul hz))
      (k _ (subset_union_right.trans hc) (right_ne_zero_of_mul hz))
    exact ⟨z.1,fun f => Prod.ext (Subtype.ext (z.2 f).1) (Subtype.ext (z.2 f).2)⟩
  refine ⟨union_subset ha hb,_,apply_mem_map₂ (I.mul d s) hx hy,?_,?_⟩
  · rw [law,sum_eq_single (A,B)]
    · exact mul_ne_zero nx ny
    · intro p hp ne
      by_contra j
      exact ne ((aux (union_subset ha hb) p hp j).2 rfl)
    · intro he
      exact (he (mem_filter.mpr ⟨mem_univ _,h,rfl⟩)).elim
  intro C hc nz
  rw [law] at nz
  obtain ⟨p,hp,z⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact (aux hc p hp z).1

omit [CharZero K] in
theorem countPairs (P : Finset (Word n d × Word n s)) (T : Finset (Word n (s+d)))
    (h : ∀ p ∈ P, Disjoint p.1.val p.2.val ∧ ∃ C ∈ T, C.val = p.1.val ∪ p.2.val) :
    P.card ≤ (s+d).choose d*T.card := by
  let f := fun p : Word n d × Word n s => p.1.val ∪ p.2.val
  have g : P.image f ⊆ T.image Subtype.val := by
    intro A ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    exact mem_image.mpr (h p hp).2
  refine (card_le_mul_card_image P ((s+d).choose d) (f:=f) ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card g).trans card_image_le))
  intro C hc
  obtain ⟨A,_,rfl⟩ := mem_image.mp (g hc)
  rw [show (s+d).choose d = (A.val.powersetCard d).card by rw [card_powersetCard,A.property]]
  apply card_le_card_of_injOn (fun p => p.1.val)
  · intro p hp
    exact mem_powersetCard.mpr ⟨by rw [← (mem_filter.mp hp).2]; exact subset_union_left,p.1.property⟩
  intro p hp q hq eq
  change p.1.val = q.1.val at eq
  have sub (p) (hp : p ∈ P.filter fun p => f p = A.val) : A.val \ p.1.val = p.2.val := by
    obtain ⟨u,v⟩ := mem_filter.mp hp
    rw [← v]
    exact union_sdiff_cancel_left (h p u).1
  exact Prod.ext (Subtype.ext eq) (Subtype.ext (by rw [← sub p hp,← sub q hq,eq]))
