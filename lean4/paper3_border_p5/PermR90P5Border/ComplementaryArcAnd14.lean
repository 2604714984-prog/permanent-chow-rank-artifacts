module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Complementary batches, dual capacity certificates, and the two support corrections. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border
open Module LinearMap Finset

section Duality
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K U]

def hit (E W : Submodule K U) := finrank K ↥(E ⊓ W)

def leak (E W : Submodule K U) := finrank K ↥(E.map W.mkQ)

theorem restricted_rank (f : U →ₗ[K] V) (S : Submodule K U) :
    finrank K (range (f.domRestrict S)) + finrank K ↥(S ⊓ ker f) = finrank K S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [ker_domRestrict, ← S.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

theorem leak_hit (E W : Submodule K U) : leak E W + hit E W = finrank K E := by
  have h := restricted_rank W.mkQ E
  rw [Submodule.ker_mkQ, domRestrict, range_comp, Submodule.range_subtype] at h
  exact h

theorem leak_mono {E F : Submodule K U} (W : Submodule K U) (h : E ≤ F) :
    leak E W ≤ leak F W := Submodule.finrank_mono (Submodule.map_mono h)

theorem hit_mono {E F : Submodule K U} (W : Submodule K U) (h : E ≤ F) :
    hit E W ≤ hit F W := Submodule.finrank_mono (inf_le_inf h le_rfl)

theorem annihilator_rank (Θ : Dual K U →ₗ[K] V) (E W : Submodule K U)
    (hk : ker Θ = W.dualAnnihilator) :
    finrank K (range (Θ.domRestrict E.dualAnnihilator)) + hit E W = finrank K W := by
  have r := restricted_rank Θ E.dualAnnihilator
  rw [hk, ← Submodule.dualAnnihilator_sup_eq] at r
  have e := Subspace.finrank_add_finrank_dualAnnihilator_eq E
  have s := Subspace.finrank_add_finrank_dualAnnihilator_eq (E ⊔ W)
  have i := Submodule.finrank_sup_add_finrank_inf_eq E W
  unfold hit
  omega

variable [FiniteDimensional K V]

theorem complementary (Θ : Dual K U →ₗ[K] V) (E W : Submodule K U) (F Z : Submodule K V)
    (hk : ker Θ = W.dualAnnihilator) (hr : range Θ ≤ Z)
    (hc : ∀ f ∈ E.dualAnnihilator, Θ f ∈ F) :
    finrank K W ≤ hit F Z + hit E W := by
  have h : range (Θ.domRestrict E.dualAnnihilator) ≤ F ⊓ Z := by
    rintro _ ⟨x, rfl⟩
    exact ⟨hc _ x.property, hr ⟨x, rfl⟩⟩
  rw [← annihilator_rank Θ E W hk]
  exact Nat.add_le_add_right (Submodule.finrank_mono h) _

/-- An integral lift is evaluated on the total sum. No value map on individual poles. -/
theorem arc_complementary {ι σ L P D : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [Field L]
    [AddCommGroup P] [Module L P] (I J : Finset ι) (split : IsCompl I J)
    (out : ι → σ → P) (coeff : D → ι → σ → L) (Fgen : Submodule L P)
    (hout : ∀ i ∈ I, ∀ s, out i s ∈ Fgen)
    (Θ : Dual K U →ₗ[K] V) (E W : Submodule K U) (F Z : Submodule K V)
    (hk : ker Θ = W.dualAnnihilator) (hr : range Θ ≤ Z)
    (lift : ∀ f ∈ E.dualAnnihilator, ∃ g : D,
      (∀ j ∈ J, ∀ s, coeff g j s = 0) ∧
      ((∑ i, ∑ s, coeff g i s • out i s) ∈ Fgen → Θ f ∈ F)) :
    finrank K W ≤ hit F Z + hit E W := by
  apply complementary Θ E W F Z hk hr
  intro f hf
  obtain ⟨g, hg, reduce⟩ := lift f hf
  apply reduce
  apply Submodule.sum_mem
  intro i _
  have h : i ∈ I ∪ J := by rw [show I ∪ J = univ from split.sup_eq_top]; simp
  apply Submodule.sum_mem
  intro s _
  rcases mem_union.mp h with hi | hj
  · exact Fgen.smul_mem _ (hout i hi s)
  · rw [hg i hj s, zero_smul]
    exact Fgen.zero_mem

theorem complementary_both (Θ : Dual K U →ₗ[K] V) (Ψ : Dual K V →ₗ[K] U)
    (A B W : Submodule K U) (C D Z : Submodule K V)
    (hk : ker Θ = W.dualAnnihilator) (hr : range Θ ≤ Z)
    (hk' : ker Ψ = Z.dualAnnihilator) (hr' : range Ψ ≤ W)
    (h : ∀ f ∈ B.dualAnnihilator, Θ f ∈ C)
    (h' : ∀ f ∈ D.dualAnnihilator, Ψ f ∈ A) :
    finrank K W ≤ hit C Z + hit B W ∧ finrank K Z ≤ hit A W + hit D Z :=
  ⟨complementary Θ B W C Z hk hr h, complementary Ψ D Z A W hk' hr' h'⟩

end Duality

section Support
theorem one_sign_ne_zero {K : Type*} [Field K] {c s : K} (hc : c ≠ 0)
    (hs : s = 1 ∨ s = -1) : c * s ≠ 0 := by
  rcases hs with rfl | rfl <;> simp [hc]

theorem one_sign_empty {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    {s : K | (s = 1 ∨ s = -1) ∧ c * s = 0} = ∅ := by
  ext s
  exact iff_of_false (fun h => one_sign_ne_zero hc h.1 h.2) (by simp)

theorem pair_mass : (2 : ℚ) / 16 * (1/4) = 1/32 := by norm_num

theorem pair_gap : (1 : ℚ) / 48 < 1/32 := by norm_num

theorem pair_sum : (5 : ℚ) / 16 + (2/16)*(1/4) = 11/32 := by norm_num

theorem pair_strict : (1 : ℚ) / 3 < 11/32 := by norm_num

theorem pair_excluded {x y : ℚ} (hx : 5/16 ≤ x) (hy : (2/16)*(1/4) ≤ y)
    (short : x+y < 1/3) : False := by linarith [pair_sum, pair_strict]
end Support

namespace Five

/-- Triangle capacity of an edge set in K₅. -/
def g (u : ℕ) := if u < 3 then 0 else if u < 5 then 1 else if u < 6 then 2
  else if u < 8 then 4 else if u < 9 then 5 else if u < 10 then 7 else 10

def a (u : ℕ) := if u = 0 then 0 else if u ≤ 1 then 3 else if u ≤ 2 then 5
  else if u ≤ 4 then 6 else if u ≤ 5 then 8 else if u ≤ 7 then 9 else 10

theorem dual_capacity {i j : ℕ} (hi : i ≤ 10) : a i ≤ j ↔ i ≤ g j := by
  unfold a g
  split_ifs <;> omega

theorem g_mono : Monotone g := by
  intro i j h
  unfold g
  split_ifs <;> omega

def digits (x : ℕ) := (List.range 10).filter (fun i => x.testBit i)

/-- Edge indices in lexicographic order 01,02,03,04,12,13,14,23,24,34. -/
def triangles (x : ℕ) :=
  [[0,1,4],[0,2,5],[0,3,6],[1,2,7],[1,3,8],[2,3,9],[4,5,7],
    [4,6,8],[5,6,9],[7,8,9]].filter (fun t => t.all x.testBit)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem triangle_check : (List.range 1024).all
    (fun x => decide ((triangles x).length ≤ g (digits x).length)) = true := by decide +kernel

theorem triangles_le (x : ℕ) (hx : x < 1024) :
    (triangles x).length ≤ g (digits x).length :=
  of_decide_eq_true (List.all_eq_true.mp triangle_check x (List.mem_range.mpr hx))

def steps := [0,3,5,6,8,9,10]

theorem round_down (u : ℕ) : a (g u) ≤ u := (dual_capacity (by
  unfold g
  split_ifs <;> decide)).mpr le_rfl

theorem step_mem (u : ℕ) : a (g u) ∈ steps := by
  unfold g
  split_ifs <;> decide

theorem same_value (u : ℕ) : g (a (g u)) = g u := by
  apply Nat.le_antisymm (g_mono (round_down u))
  exact (dual_capacity (by unfold g; split_ifs <;> decide)).mp le_rfl

theorem step_mono {u v : ℕ} (h : u ≤ v) : a (g u) ≤ a (g v) := by
  apply (dual_capacity (by unfold g; split_ifs <;> decide)).mpr
  rw [same_value]
  exact g_mono h

/-- A pair in this list is a lower bound on used edges and an upper bound on triangles.
Consecutive equal values of g may be replaced by the left endpoint of the plateau. -/
def profiles : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  := List.rec (motive := fun _ => ℕ → List (ℕ × ℕ)) (fun _ => [(0,0)])
    (fun w _ prev u => (steps.filter (· ≤ u)).flatMap fun v =>
      (prev v).map fun z => (w.1*v + z.1, w.2*g v + z.2))

def weights : List (ℕ × ℕ) := [(3,1),(2,1),(1,2),(2,1),(1,2),(1,3)]

def certified (z : ℕ × ℕ) : Bool :=
  decide ((z.1 ≤ 44 → z.2 ≤ 17) ∧ (z.1 ≤ 47 → z.2 ≤ 19) ∧
    (z.1 ≤ 58 → z.2 ≤ 31) ∧ (z.1 ≤ 77 → z.2 ≤ 48))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem reverse_check : (profiles weights 10).all certified = true := by decide +kernel

theorem profile_cons {r s u v x y : ℕ} {ws : List (ℕ × ℕ)} (hv : v ∈ steps) (hu : v ≤ u)
    (h : (x,y) ∈ profiles ws v) :
    (r*v+x, s*g v+y) ∈ profiles ((r,s)::ws) u := by
  change _ ∈ (steps.filter (· ≤ u)).flatMap (fun v =>
    (profiles ws v).map fun z => (r*v+z.1,s*g v+z.2))
  exact List.mem_flatMap.mpr ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true hu⟩,
    List.mem_map.mpr ⟨(x,y), h, rfl⟩⟩

/-- Only the last row of each nonempty jump interval contributes to summation by parts. -/
def FibreBound (edges faces : ℕ) : Prop :=
  ∃ b c d e f h : ℕ, b ≤ 10 ∧ c ≤ b ∧ d ≤ c ∧ e ≤ d ∧ f ≤ e ∧ h ≤ f ∧
    3*b + 2*c + d + 2*e + f + h ≤ edges ∧
    faces ≤ g b + g c + 2*g d + g e + 2*g f + 3*g h

theorem compress {x y : ℕ} (hxy : FibreBound x y) :
    ∃ z ∈ profiles weights 10, z.1 ≤ x ∧ y ≤ z.2 := by
  obtain ⟨b,c,d,e,f,h,hb,hc,hd,he,hf,hh,hx,hy⟩ := hxy
  refine ⟨(3*a (g b)+(2*a (g c)+(1*a (g d)+(2*a (g e)+(1*a (g f)+(1*a (g h)+0))))),
    1*g (a (g b))+(1*g (a (g c))+(2*g (a (g d))+(1*g (a (g e))+
      (2*g (a (g f))+(3*g (a (g h))+0)))))), ?_, ?_⟩
  · unfold weights
    refine profile_cons (step_mem b) ((round_down b).trans hb) ?_
    refine profile_cons (step_mem c) (step_mono hc) ?_
    refine profile_cons (step_mem d) (step_mono hd) ?_
    refine profile_cons (step_mem e) (step_mono he) ?_
    refine profile_cons (step_mem f) (step_mono hf) ?_
    exact profile_cons (step_mem h) (step_mono hh) (x := 0) (y := 0) (by simp [profiles])
  · simp only [same_value]
    have := round_down b
    have := round_down c
    have := round_down d
    have := round_down e
    have := round_down f
    have := round_down h
    constructor <;> omega

theorem reverse_capacity {x y : ℕ} (h : FibreBound x y) :
    (19 ≤ y → 45 ≤ x) ∧ (20 ≤ y → 48 ≤ x) ∧ (32 ≤ y → 59 ≤ x) ∧
    (49 ≤ y → 78 ≤ x) := by
  obtain ⟨z,hz,hx,hy⟩ := compress h
  have hv := List.all_eq_true.mp reverse_check z hz
  unfold certified at hv
  have := of_decide_eq_true hv
  omega

theorem b19_witness : FibreBound 45 19 :=
  ⟨9,6,6,0,0,0,by decide⟩

theorem b19 {x : ℕ} : FibreBound x 19 ↔ 45 ≤ x := by
  constructor
  · exact fun h => (reverse_capacity h).1 le_rfl
  · intro h
    obtain ⟨b,c,d,e,f,g,hb,hc,hd,he,hf,hg,hx,hy⟩ := b19_witness
    exact ⟨b,c,d,e,f,g,hb,hc,hd,he,hf,hg,hx.trans h,hy⟩


theorem b20_witness : FibreBound 48 20 := ⟨10,6,6,0,0,0,by decide⟩

theorem b32_witness : FibreBound 59 32 := ⟨10,10,9,0,0,0,by decide⟩

theorem b49_witness : FibreBound 78 49 := ⟨10,10,10,6,6,0,by decide⟩

/-- The two directions use the same four numbers. -/
structure Split (p q : ℕ) where
  x : ℕ
  y : ℕ
  u : ℕ
  v : ℕ
  leftCap : x ≤ 10*p
  rightCap : u ≤ 10*q
  forward : 100 ≤ y + u
  backward : 100 ≤ v + x

variable {p q : ℕ}

def leftLoss (s : Split p q) := 10*p - s.x

def rightLoss (s : Split p q) := 10*q - s.u

theorem left_budget (s : Split p q) : s.x + leftLoss s = 10*p :=
  Nat.add_sub_of_le s.leftCap

theorem right_budget (s : Split p q) : s.u + rightLoss s = 10*q :=
  Nat.add_sub_of_le s.rightCap

theorem single_loss {a b : ℕ} (dim : a + b = 10) (rect : a ≤ 1) : 9 ≤ b := by omega

theorem one_rectangle {α : Type*} [DecidableEq α] {A B T : Finset α}
    (ha : A.card = 4) (hb : B.card = 4) (ht : T.card = 5)
    (hab : A ⊆ T) (hbb : B ⊆ T) (hs : A ≠ B → (A ∩ B).card ≤ 2) : A = B := by
  by_contra h
  have := card_le_card (union_subset hab hbb)
  have := card_union_add_card_inter A B
  have := hs h
  omega

theorem fibres_of_sorted {x y a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : ℕ}
    (sorted : a₁ ≤ 10 ∧ a₂ ≤ a₁ ∧ a₃ ≤ a₂ ∧ a₄ ≤ a₃ ∧ a₅ ≤ a₄ ∧
      a₆ ≤ a₅ ∧ a₇ ≤ a₆ ∧ a₈ ≤ a₇ ∧ a₉ ≤ a₈ ∧ a₁₀ ≤ a₉)
    (total : a₁+a₂+a₃+a₄+a₅+a₆+a₇+a₈+a₉+a₁₀ ≤ x)
    (count : y ≤ g a₃ + g a₅ + 2*g a₆ + g a₈ + 2*g a₉ + 3*g a₁₀) :
    FibreBound x y := by
  exact ⟨a₃,a₅,a₆,a₈,a₉,a₁₀,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,count⟩

theorem five_hits (s : Split 5 9) (hu : 9 ≤ rightLoss s) : 19 ≤ s.y := by
  have := right_budget s
  have := s.forward
  omega

theorem five_cap (s : Split 5 9) (hx : 9 ≤ leftLoss s) : s.x ≤ 41 := by
  have := left_budget s
  omega

theorem exclude14 (s : Split 5 9) (hx : 9 ≤ leftLoss s) (hu : 9 ≤ rightLoss s)
    (hs : FibreBound s.x s.y) : False := by
  have := (reverse_capacity hs).1 (five_hits s hu)
  have := five_cap s hx
  omega

theorem lower15 {m : ℕ} (arc : m ≤ 14 → ∃ s : Split 5 9,
    9 ≤ leftLoss s ∧ 9 ≤ rightLoss s ∧ FibreBound s.x s.y) : 15 ≤ m := by
  by_contra! h
  obtain ⟨s,hl,hr,hf⟩ := arc (by omega)
  exact exclude14 s hl hr hf

theorem nine_hits (s : Split 9 6) (hu : 9 ≤ rightLoss s) : 49 ≤ s.y := by
  have := right_budget s
  have := s.forward
  omega

theorem nine_leak (s : Split 9 6) (hu : 9 ≤ rightLoss s) (hf : FibreBound s.x s.y) :
    leftLoss s ≤ 12 := by
  have := (reverse_capacity hf).2.2.2 (nine_hits s hu)
  have := left_budget s
  omega

theorem pair_rectangles {loss hits : ℕ} (h : loss ≤ 12) (hd : loss + hits = 20) :
    8 ≤ hits := by omega

theorem seven_hits (s : Split 7 8) (hu : 12 ≤ rightLoss s) : 32 ≤ s.y := by
  have := right_budget s
  have := s.forward
  omega

theorem seven_eight (s : Split 7 8) (hf : FibreBound s.x s.y) :
    leftLoss s ≤ 11 ∨ rightLoss s ≤ 11 := by
  by_cases h : 12 ≤ rightLoss s
  · have := (reverse_capacity hf).2.2.1 (seven_hits s h)
    have := left_budget s
    omega
  · omega

end Five

section Integral
variable {R K L : Type*} [CommRing R] [Field K] [Field L] {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β]

def coordinates (f : Dual K (α → K)) (i : α) : K := f (Pi.single i 1)

theorem coordinates_apply (f : Dual K (α → K)) (x : α → K) :
    ∑ i, coordinates f i * x i = f x := by
  have he : ∑ i, x i • (Pi.single i 1 : α → K) = x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    _ = f (∑ i, x i • (Pi.single i 1 : α → K)) := by
      rw [map_sum]
      exact sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]; rfl)
    _ = _ := congrArg f he

def correct (P : α → α → R) (w : α → R) (i : α) := w i - ∑ j, w j * P j i

theorem lift_dual (π : R →+* K) (onto : Function.Surjective π)
    (P : α → α → R) (E : Submodule K (α → K))
    (cols : ∀ i, (fun j => π (P j i)) ∈ E) (f : Dual K (α → K))
    (hf : f ∈ E.dualAnnihilator) :
    ∃ w : α → R, ∀ i, π (correct P w i) = coordinates f i := by
  choose w hw using fun i => onto (coordinates f i)
  refine ⟨w,fun i => ?_⟩
  simp only [correct,map_sub,map_sum,map_mul,hw]
  rw [coordinates_apply f (fun j => π (P j i)),(E.mem_dualAnnihilator f).mp hf _ (cols i),sub_zero]

omit [DecidableEq α] in
theorem annihilate_fixed (ι : R →+* L) (P : α → α → R) (w : α → R) (x : α → L)
    (fix : ∀ i, ∑ j, ι (P i j)*x j = x i) : ∑ i, ι (correct P w i)*x i = 0 := by
  simp only [correct,map_sub,map_sum,map_mul,sub_mul,sum_sub_distrib,sum_mul,mul_assoc]
  rw [sum_comm (f := fun i j => ι (w j) * (ι (P j i) * x i))]
  simp only [← mul_sum,fix,sub_self]

/-- R can be the valuation ring. P is an integral projection onto the split lattice.
The rows of Q are integral, while every individual summand lives in L. -/
theorem integral_complementary {τ σ : Type*} [Fintype τ] [DecidableEq τ] [Fintype σ]
    (π : R →+* K) (onto : Function.Surjective π) (ι : R →+* L)
    (I J : Finset τ) (split : IsCompl I J)
    (x : τ → σ → α → L) (y : τ → σ → β → L)
    (P : α → α → R) (Q : α → β → R)
    (E W : Submodule K (α → K)) (F Z : Submodule K (β → K))
    (gen : Submodule L (β → L))
    (cols : ∀ i, (fun j => π (P j i)) ∈ E)
    (fixed : ∀ t ∈ J, ∀ s i, ∑ j, ι (P i j) * x t s j = x t s i)
    (out : ∀ t ∈ I, ∀ s, y t s ∈ gen)
    (total : ∀ i b, ι (Q i b) = ∑ t, ∑ s, x t s i * y t s b)
    (special : ∀ z : β → R, (fun b => ι (z b)) ∈ gen → (fun b => π (z b)) ∈ F)
    (Θ : Dual K (α → K) →ₗ[K] (β → K))
    (value : ∀ f b, Θ f b = ∑ i, coordinates f i * π (Q i b))
    (hk : ker Θ = W.dualAnnihilator) (hr : range Θ ≤ Z) :
    finrank K W ≤ hit F Z + hit E W := by
  let coeff := fun (w : α → R) t s => ∑ i, ι (correct P w i) * x t s i
  apply arc_complementary I J split y coeff gen out Θ E W F Z hk hr
  intro f hf
  obtain ⟨w,hw⟩ := lift_dual π onto P E cols f hf
  refine ⟨w,fun t ht s => annihilate_fixed ι P w (x t s) (fixed t ht s),?_⟩
  intro h
  let z := fun b => ∑ i, correct P w i * Q i b
  have hz : (fun b => ι (z b)) = ∑ t, ∑ s, coeff w t s • y t s := by
    funext b
    simp only [z,coeff,map_sum,map_mul,total,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      sum_mul,mul_assoc]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have he : Θ f = fun b => π (z b) := by
    funext b
    simp only [value,z,map_sum,map_mul,hw]
  rw [he]
  exact special z (hz.symm ▸ h)

end Integral


end PermR90P5Border
