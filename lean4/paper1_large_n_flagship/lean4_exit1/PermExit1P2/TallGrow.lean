module

public import PermExit1P2.TallLinear
public import PermExit1P2.TallSupply

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

abbrev size (b d k : ℕ) := deg (deg 1 d (b+1)) 2 k
theorem sizeEq (b d k : ℕ) : size b d k = degreeD b d k := by
  rw [size,degEq,degEq,degreeD];ring

def fuel (b d k : ℕ) (c : ℝ) (l : ℕ) :=
  ((etaZ:ℝ)/2)^(b+1)*(c^2/(512*(4*(4*(degreeD b d k:ℝ)*l))^2))^k / (degreeD b d k).factorial

def price (b d k : ℕ) (c : ℝ) (l N : ℕ) :=
  c/8*fuel b d k c l*(N:ℝ)^(degreeD b d k-1)

def good (V : Space K n d) (G : Flags n) (ξ : Fin n → ℝ) :=
  (heads V G ξ 0).filter fun A => 0 < wt ξ A

theorem single (X : Space K n 1) {G S : Flags n} (sub : S ⊆ G) {t : ℝ} (lo : ∀ i ∈ S, t ≤ ξ i)
    (r : c/8*S.card ≤ dim (_root_.Perm86.P2.Lex.cols X S)) :
    c/8*S.card ≤ count X G ξ t := by
  let f := fun i : Fin n => (⟨{i},by simp⟩ : Word n 1)
  have a : dim (_root_.Perm86.P2.Lex.cols X S) = rank X (S.image f) := by
    rw [rank,coe_image,Set.image_image]
    rfl
  rw [a] at r
  rw [count,Nat.factorial_one,Nat.cast_one,mul_one]
  apply r.trans
  apply headRank
  intro A h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact ⟨singleton_subset_iff.mpr (sub hi),by simpa [wt,f] using lo i hi⟩

variable [CharZero K] {I : P2BridgeInterface K n} {k l : ℕ}

abbrev block (I : P2BridgeInterface K n) (b k : ℕ) (Z : Space K n d) (X : Space K n 1)
    (J : Space K n 2) : Space K n (size b d k) :=
  stack I J (stack I Z X (b+1)) k

omit [CharZero K] in
theorem normalize (b d k N l : ℕ) (c z : ℝ) :
    c/8*z*((etaZ:ℝ)/2*N^d)^(b+1)*
      (c^2/(512*(4*(4*(degreeD b d k:ℝ)*l))^2)*N^2)^k =
    price b d k c l N*z*(size b d k).factorial := by
  have h : degreeD b d k - 1 = d*(b+1)+2*k := by unfold degreeD;ring_nf;omega
  rw [price,h,pow_add _ (d*(b+1)),pow_mul,pow_mul]
  unfold fuel
  rw [sizeEq]
  have hp := Nat.factorial_pos (degreeD b d k)
  rw [mul_pow,mul_pow]
  field_simp


theorem grow (law : Product I) {Z : Space K n d} {X : Space K n 1} {J : Space K n 2}
    {G : Flags n} (N : ℕ) (ep : 0 < (etaZ:ℝ))
    (z : supply Z G ξ (d*(-(l:ℝ))) (degreeD b d k) ((etaZ:ℝ)/2*N^d))
    {t w a x : ℝ}
    (j : supply J G ξ t (degreeD b d k) (c^2/(512*(4*(4*(degreeD b d k:ℝ)*l))^2)*N^2))
    (y : c/8*x ≤ count X G ξ w)
    (cut : a < w+(↑(b+1:ℕ):ℝ)*(d*(-(l:ℝ)))+k*t) (pa : 0 ≤ a) :
    price b d k c l N*x ≤
      (((good (block I b k Z X J) G ξ).filter fun A => a < wt ξ A).card:ℝ) := by
  have s : deg (deg 1 d (b+1)) 2 k = degreeD b d k := sizeEq _ _ _
  rw [degEq,degEq] at s
  have h := countStack law X z (by positivity) w (b+1) (by omega)
  have g := countStack law (stack I Z X (b+1)) j (by positivity)
    (w+(↑(b+1:ℕ):ℝ)*(d*(-(l:ℝ)))) k (by rw [degEq,s])
  have u := (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right y (by positivity : 0 ≤ ((etaZ:ℝ)/2*N^d)^(b+1))).trans h)
    (by positivity : 0 ≤ (c^2/(512*(4*(4*(degreeD b d k:ℝ)*l))^2)*N^2)^k)).trans g
  rw [normalize] at u
  have m := le_of_mul_le_mul_right u (by exact_mod_cast Nat.factorial_pos (size b d k) :
    (0:ℝ) < (size b d k).factorial)
  apply m.trans
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A ha
  obtain ⟨ha,hb⟩ := (mem_filter.mp ha).2
  have aa := cut.trans_le hb
  have ap := pa.trans_lt aa
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,ap⟩,aa⟩
  unfold heads
  rw [mem_filter]
  exact ⟨mem_univ _,ha,ap.le⟩
