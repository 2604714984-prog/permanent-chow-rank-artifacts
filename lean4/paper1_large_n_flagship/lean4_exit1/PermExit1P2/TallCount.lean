module

public import PermExit1P2.TallMultiply

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

def avoidHeads (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ) (A : Flags n) :=
  (heads V U ξ t).filter fun B => Disjoint B.val A

def supply (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ) (D : ℕ) (a : ℝ) :=
  ∀ A : Flags n, A.card ≤ D → a ≤ (avoidHeads V U ξ t A).card

def count (V : Space K n d) (U : Flags n) (ξ : Fin n → ℝ) (t : ℝ) : ℝ :=
  (heads V U ξ t).card * (d.factorial:ℝ)

variable [CharZero K] {I : P2BridgeInterface K n} {D : ℕ} {a t w : ℝ}

theorem oneStep (law : Product I) {V : Space K n d} (W : Space K n s)
    (g : supply V U ξ t D a) (hs : s ≤ D) (w : ℝ) :
    count W U ξ w * a ≤ count (map₂ (I.mul d s) V W) U ξ (w+t) := by
  let T := heads W U ξ w
  let P := (univ ×ˢ T).filter fun p : Word n d × Word n s =>
    p.1 ∈ avoidHeads V U ξ t p.2.val
  let M := heads (map₂ (I.mul d s) V W) U ξ (w+t)
  have h : P.card ≤ (s+d).choose d*M.card := by
    apply countPairs
    intro p hp
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    obtain ⟨hb,u⟩ := (mem_filter.mp (mem_product.mp hp).2).2
    obtain ⟨k,l⟩ := mem_filter.mp hq
    obtain ⟨ha,v⟩ := (mem_filter.mp k).2
    refine ⟨l,_,mem_filter.mpr ⟨mem_univ _,firstMul law ha hb l,?_⟩,rfl⟩
    change w+t ≤ ∑ i ∈ p.1.val ∪ p.2.val, ξ i
    rw [sum_union l,add_comm]
    exact add_le_add v u
  have z : (T.card:ℝ)*a ≤ P.card := by
    have mp : Set.MapsTo Prod.snd (↑P : Set (Word n d × Word n s)) ↑T :=
      fun _ hp => (mem_product.mp (mem_filter.mp hp).1).2
    rw [card_eq_sum_card_fiberwise mp,Nat.cast_sum,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro B _
    rename_i hb
    apply (g B.val (B.property.le.trans hs)).trans
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun A => (A,B))
    · intro A ha
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,hb⟩,ha⟩,rfl⟩
    exact fun _ _ _ _ eq => congrArg Prod.fst eq
  have k : (P.card:ℝ) ≤ (s+d).choose d * (M.card:ℝ) := by exact_mod_cast h
  have f : (↑((s+d).choose d):ℝ) * s.factorial * d.factorial = (s+d).factorial := by
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial s d
  have df : (1:ℝ) ≤ d.factorial := by exact_mod_cast Nat.factorial_pos d
  change (T.card:ℝ)*s.factorial*a ≤ (M.card:ℝ)*(s+d).factorial
  rw [mul_right_comm,← f]
  exact (mul_le_mul_of_nonneg_right (z.trans k) (Nat.cast_nonneg _)).trans
    ((le_mul_of_one_le_right (by positivity) df).trans_eq (by ring))

def deg (s d : ℕ) : ℕ → ℕ
  | 0 => s
  | k+1 => deg s d k + d

theorem degEq (s d k : ℕ) : deg s d k = s+d*k := by
  induction k with
  | zero => simp [deg]
  | succ k ih => rw [deg,ih,Nat.mul_succ,Nat.add_assoc]

def stack (I : P2BridgeInterface K n) (V : Space K n d) (W : Space K n s) :
    ∀ k, Space K n (deg s d k)
  | 0 => W
  | k+1 => map₂ (I.mul d (deg s d k)) V (stack I V W k)

theorem countStack (law : Product I) {V : Space K n d} (W : Space K n s)
    (g : supply V U ξ t D a) (ha : 0 ≤ a) (w : ℝ) (k : ℕ) (h : s+d*k ≤ D) :
    count W U ξ w * a^k ≤ count (stack I V W k) U ξ (w+k*t) := by
  induction k with
  | zero => simp [stack, deg]
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at h
    have l : s+d*k ≤ D := by omega
    rw [pow_succ,← mul_assoc,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    apply (mul_le_mul_of_nonneg_right (ih l) ha).trans
    rw [stack]
    exact oneStep law (stack I V W k) g (by rw [degEq]; exact l) (w+k*t)
