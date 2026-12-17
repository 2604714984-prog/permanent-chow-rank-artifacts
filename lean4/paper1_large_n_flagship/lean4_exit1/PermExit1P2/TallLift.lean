module

public import PermExit1P2.TallInterior

@[expose] public section
noncomputable section
namespace Perm86.P2.Tall
open Real Finset Module Submodule
open scoped Classical
universe u
variable {K : Type u} [Field K] {n d s b : ℕ} {L : Parent K n}
    {U R H : Flags n} {ξ : Fin n → ℝ} {src : P2NumericInterface} {c : ℝ}

open Quad (grade number stage part before mass tauSum timeEnd pieceImage)
variable [CharZero K] {I : P2BridgeInterface K n}
    {J : Space K n d} {x : Layer K n d} {Y : Space K n s} {y : Layer K n s} {k : ℕ}

omit [CharZero K] in
theorem pairGrades {C : Word n (s+d)} {p : Word n d × Word n s} (hp : p ∈ pairs C d s)
    (H : Flags n) : grade H p.2 ≤ grade H C ∧
    (grade H C ≤ grade H p.2 → Disjoint p.1.val H) := by
  obtain ⟨h,d⟩ := (mem_filter.mp hp).2
  have m : p.2.val ∩ H ⊆ C.val ∩ H := by
    rw [← d]
    exact fun i hi => mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp hi).1,(mem_inter.mp hi).2⟩
  by_cases a : p.2.val ∩ H = C.val ∩ H
  · refine ⟨(congrArg number a).le,fun _ => disjoint_left.mpr ?_⟩
    intro i hi hh
    have g : i ∈ C.val ∩ H := by rw [← d];exact mem_inter.mpr ⟨mem_union_left _ hi,hh⟩
    rw [← a] at g
    exact disjoint_left.mp h hi (mem_inter.mp g).1
  have g : grade H p.2 < grade H C := before (card_lt_card ⟨m,fun u => a (Subset.antisymm m u)⟩)
  exact ⟨g.le,fun u => (g.not_ge u).elim⟩

theorem filteredMul (law : Product I) (hx : x ∈ clean J R)
    (hy : y ∈ stage H Y k) :
    (∀ C, grade H C < k → I.mul d s x y C = 0) ∧
    Quad.mask K (s+d) H k (I.mul d s x y) =
      I.mul d s (mask K d (Rᶜ \ H) x) (Quad.mask K s H k y) := by
  constructor
  · intro C hc
    rw [law]
    exact sum_eq_zero fun p hp => by rw [hy.2 _ ((pairGrades hp H).1.trans_lt hc),mul_zero]
  funext C
  change (if grade H C = k then I.mul d s x y C else 0) = _
  rw [law,law]
  have zero : (0:K) = ∑ _p ∈ pairs C d s, (0:K) := by simp
  conv_lhs => arg 3;rw [zero]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hd,ha⟩ := pairGrades hp H
  change (if grade H C = k then x p.1*y p.2 else 0) =
    (if p.1.val ⊆ Rᶜ \ H then x p.1 else 0)*(if grade H p.2 = k then y p.2 else 0)
  by_cases z : x p.1 = 0
  · simp [z]
  have hr : p.1.val ⊆ Rᶜ := fun i hi => mem_compl.mpr (fun a => z (cleanZero hx _ a hi))
  by_cases eq : grade H C = grade H p.2
  · have a : p.1.val ⊆ Rᶜ \ H := fun i hi =>
      mem_sdiff.mpr ⟨hr hi,fun h => disjoint_left.mp (ha eq.le) hi h⟩
    simp [eq,a,mul_ite]
  have g : ¬p.1.val ⊆ Rᶜ \ H := by
    intro a
    apply eq
    apply congrArg number
    have d := (mem_filter.mp hp).2.2
    rw [← d]
    ext i
    simp only [mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.resolve_left (fun u => (mem_sdiff.mp (a u)).2 h.2),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  rw [ite_eq_right g,zero_mul]
  split
  · rw [hy.2 _ (by omega),mul_zero]
  · rfl

theorem productComm (law : Product I)
    (h : x ∈ clean J R) {i} (hi : i ∈ R) (y : Layer K n s) :
    wordProject K (s+d) i (I.mul d s x y) = I.mul d s x (wordProject K s i y) := by
  funext C
  change (if i ∈ C.val then I.mul d s x y C else 0) = _
  rw [law,law]
  have zero : (0:K) = ∑ _p ∈ pairs C d s, (0:K) := by simp
  conv_lhs => arg 3; rw [zero]
  rw [← sum_ite_irrel]
  apply sum_congr rfl
  intro p hp
  have eq := (mem_filter.mp hp).2.2
  change (if i ∈ C.val then x p.1*y p.2 else 0) =
    x p.1*(if i ∈ p.2.val then y p.2 else 0)
  by_cases ha : i ∈ p.1.val
  · simp [cleanZero h _ hi ha]
  simp [← eq,ha,mul_ite]


def path (Y : Space K n s) (f : Fin n → Bool) : Initial.History n → Space K n s
  | [] => Y
  | i::r => piece (path Y f r) i (f i)

theorem pathLift (law : Product I) (J : Space K n d) (Y : Space K n s)
    (f : Fin n → Bool) (r : Initial.History n) :
    ∀ w ∈ clean J r.toFinset, ∀ u ∈ path Y f r, I.mul d s w u ∈ path (map₂ (I.mul d s) J Y) f r := by
  induction r with
  | nil => exact fun _ hx _ hy => apply_mem_map₂ _ hx.1 hy
  | cons i r ih =>
    intro w hw
    have h : w ∈ clean J r.toFinset := by
      refine ⟨hw.1,LinearMap.mem_ker.mpr ?_⟩
      funext D
      obtain ⟨j,hj,hv⟩ := (mem_filter.mp D.property).2
      exact cleanZero hw D.val (by simp [hv]) hj
    exact pieceImage _ _ i (f i) _ (ih w h) (productComm law hw (by simp))

theorem allParts (law : Product I) (J W : Space K n d) (Y : Space K n s)
    (f : Fin n → Bool) (r : Initial.History n) (h : W ≤ clean J r.toFinset)
    (H : Flags n) (k : ℕ) :
    map₂ (I.mul d s) (retain W (r.toFinsetᶜ \ H)) (part H (path Y f r) k) ≤
      part H (path (map₂ (I.mul d s) J Y) f r) k := by
  apply map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  obtain ⟨a,b⟩ := filteredMul law (h hx) hy
  exact ⟨_,⟨pathLift law J Y f r _ (h hx) y hy.1,a⟩,b⟩
