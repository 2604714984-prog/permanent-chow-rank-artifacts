module

public import PermR90P5Border.OrderNil
public import PermR90P5Border.CubicSaturation

/-! Positive grading of the actual graph algebra. The scaled evaluation
space of words admits projections to each degree after specialization.
Surjectivity onto that space is obtained from its exact dual dimension. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Order
open Module LinearMap IsLocalRing Finset

namespace Words
variable {R : Type*} [CommRing R] [IsLocalRing R] {α ι : Type*}
    (Y : α → ι → R)

def integral (w : List α) := (w.map (gen Y)).prod
def word (w : List α) := red Y (integral Y w)

@[simp] theorem empty : word Y [] = 1 := by simp [word,integral]

@[simp] theorem cons (a : α) (w : List α) :
    word Y (a::w) = red Y (gen Y a) * word Y w := by simp [word,integral]

theorem append (u v : List α) : word Y (u ++ v) = word Y u * word Y v := by
  simp [word,integral]

theorem in_rad (w : List α) : word Y w ∈ rad Y ^ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [cons,List.length_cons,pow_succ']
    exact Ideal.mul_mem_mul (Ideal.subset_span (Set.mem_range_self a)) ih

theorem too_long [Finite α] [Fintype ι] [IsDomain R] [IsBezout R]
    (sep : Separated Y) (hv : ∀ a i, residue R (Y a i) = 0)
    {w : List α} (h : Fintype.card ι ≤ w.length) : word Y w = 0 := by
  have hw : word Y w ∈ rad Y ^ Fintype.card ι :=
    Ideal.pow_le_pow_right h (in_rad Y w)
  rw [nil_rad Y sep hv] at hw
  exact hw

def allWords := Submodule.span (ResidueField R) (Set.range (word Y))

theorem one_word (w : List α) : word Y w ∈ allWords Y := Submodule.subset_span ⟨w,rfl⟩

theorem closure (x y : Fiber Y) (hx : x ∈ allWords Y) (hy : y ∈ allWords Y) :
    x*y ∈ allWords Y := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add x z _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x z _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
    | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
    | mem y hy =>
      obtain ⟨v,rfl⟩ := hy
      rw [← append]
      exact one_word _ _

theorem span_top : allWords Y = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := red_surjective Y y
  apply gen_induction Y (p := fun z => red Y z ∈ allWords Y) _ _ _ _ x
  · intro a
    simpa using one_word Y [a]
  · intro r
    rw [red_ground]
    simpa [Algebra.smul_def] using (allWords Y).smul_mem (residue R r) (one_word Y [])
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro x y hx hy
    rw [map_mul]
    exact closure Y _ _ hx hy

def high (l : Dual (ResidueField R) (Fiber Y)) : Ideal (Fiber Y) where
  carrier := {x | ∀ y, l (x*y) = 0}
  zero_mem' := fun y => by simp
  add_mem' := fun hx hy z => by rw [add_mul,map_add,hx _,hy _,add_zero]
  smul_mem' := fun a x hx y => by rw [smul_eq_mul,mul_comm a x,mul_assoc,hx]

theorem high_mem (l : Dual (ResidueField R) (Fiber Y)) (m : ℕ)
    (h : ∀ w : List α, m ≤ w.length → l (word Y w) = 0) (w : List α) (hw : w.length = m) :
    word Y w ∈ high Y l := by
  intro x
  have hx : x ∈ allWords Y := by rw [span_top]; trivial
  induction hx using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add,map_add,h₁,h₂,add_zero]
  | smul a x _ hx => rw [mul_smul_comm,map_smul,hx,smul_zero]
  | mem x hx =>
    obtain ⟨v,rfl⟩ := hx
    rw [← append]
    exact h _ (by simp [hw])

def layer (m : ℕ) : Set (Fiber Y) := {x | ∃ w : List α, w.length = m ∧ word Y w = x}

open scoped Pointwise in
theorem layer_span (m : ℕ) : rad Y ^ m ≤ Ideal.span (layer Y m) := by
  induction m with
  | zero =>
    have h : 1 ∈ Ideal.span (layer Y 0) := Ideal.subset_span ⟨[],rfl,empty Y⟩
    rw [(Ideal.eq_top_iff_one _).mpr h]
    exact le_top
  | succ m ih =>
    rw [pow_succ']
    apply le_trans (show rad Y * rad Y ^ m ≤ rad Y * Ideal.span (layer Y m) by gcongr)
    rw [rad,Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro _ ⟨_,⟨a,rfl⟩,_,⟨w,hw,rfl⟩,rfl⟩
    exact Ideal.subset_span ⟨a::w,by simp [hw],cons Y a w⟩

theorem kill (l : Dual (ResidueField R) (Fiber Y)) (m : ℕ)
    (h : ∀ w : List α, m ≤ w.length → l (word Y w) = 0) :
    ∀ u ∈ rad Y ^ m, l u = 0 := by
  have hle : rad Y ^ m ≤ high Y l := by
    apply le_trans (layer_span Y m)
    apply Ideal.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact high_mem Y l m h _ hw
  intro u hu
  simpa using (show ∀ y, l (u*y) = 0 from hle hu) 1

abbrev Index (α : Type*) (n : ℕ) := Σ j : Fin n, Fin j.val → α

def unpack {n : ℕ} (i : Index α n) : List α := List.ofFn i.2

theorem packed {n : ℕ} {w : List α} (hw : w.length < n) :
    ∃ i : Index α n, unpack i = w := by
  exact ⟨⟨⟨w.length,hw⟩,w.get⟩,List.ofFn_get w⟩

variable [Fintype ι]

abbrev Addr (α ι : Type*) [Fintype ι] := Index α (Fintype.card ι)

def evaluate : Dual (ResidueField R) (Fiber Y) →ₗ[ResidueField R]
    (Addr α ι → ResidueField R) where
  toFun l i := l (word Y (unpack i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype ι] in
theorem ext_word (l : Dual (ResidueField R) (Fiber Y)) (h : ∀ w, l (word Y w) = 0) : l = 0 := by
  have ht : allWords Y ≤ ker l := Submodule.span_le.mpr (by
    rintro _ ⟨w,rfl⟩
    exact mem_ker.mpr (h w))
  rw [span_top] at ht
  exact ker_eq_top.mp (top_unique ht)

theorem evaluate_injective [Finite α] [IsDomain R] [IsBezout R] (sep : Separated Y)
    (hv : ∀ a i, residue R (Y a i) = 0) :
    Function.Injective (evaluate Y) := by
  rw [← ker_eq_bot,ker_eq_bot']
  intro l hl
  apply ext_word
  intro w
  by_cases h : w.length < Fintype.card ι
  · obtain ⟨i,rfl⟩ := packed h
    exact congrFun hl i
  · rw [too_long Y sep hv (not_lt.mp h),map_zero]

end Words

open Words
variable {F K : Type*} [Field F] [Field K] {O : ValuationSubring F}
    (p : SlowParameter O (residue O) K) {ι α : Type*} [Fintype ι]
    (X : α → ι → F) (Y : α → ι → p.ring)

def evalRow (X : α → ι → F) (i : ι) (b : Addr α ι) :=
  ((unpack b).map (fun a => X a i)).prod

def rows (X : α → ι → F) := Submodule.span F (Set.range (evalRow X))

omit [Fintype ι] in
theorem eval_word (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t)
    (i : ι) (w : List α) :
    p.ring.subtype (atPoint Y i (integral Y w)) =
      p.incl ((w.map (fun a => X a i)).prod) * p.t^w.length := by
  induction w with
  | nil => simp [integral]
  | cons a w ih =>
    rw [show integral Y (a::w) = gen Y a * integral Y w by simp [integral]]
    simp only [map_mul,at_gen,ih,List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [show p.ring.subtype (Y a i) = _ from ht a i]
    ring

omit [Fintype ι] in
theorem degree_vanish (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t) (a : α) (i : ι) :
    residue p.ring (Y a i) = 0 := by
  let x := X a i
  by_cases hx : x ∈ O
  · obtain ⟨r,hr,hπ⟩ := p.ratio ⟨x,hx⟩ 1 0 (Or.inl (by decide))
    have he : r = Y a i := Subtype.ext (by simpa [ht,x] using hr)
    rw [← he,hπ]
    simp
  · have hx0 : x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    let y : O := ⟨x⁻¹, (O.mem_or_inv_mem x).resolve_left hx⟩
    have hy : residue O y = 0 := by
      by_contra hn
      obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp hn)
      have he : x⁻¹ * (z : F) = 1 := congrArg O.subtype hz
      have he' : (z : F) = x := ((inv_mul_eq_one₀ hx0).mp he).symm
      exact hx (he' ▸ z.property)
    obtain ⟨r,hr,hπ⟩ := p.ratio y 0 1 (Or.inr hy)
    have h1 : r * Y a i = 1 := by
      apply p.ring.subtype_injective
      rw [map_mul,map_one]
      change (r : K) * (Y a i : K) = 1
      rw [hr,ht]
      change p.incl x⁻¹ * p.t^0 / p.t^1 * (p.incl x * p.t) = 1
      rw [pow_zero,pow_one,mul_one,div_mul_eq_mul_div,← mul_assoc,mul_div_cancel_right₀ _ p.ne,
        ← map_mul, inv_mul_cancel₀ hx0,map_one]
    have h0 := congrArg (residue p.ring) h1
    simp [hπ] at h0

def lengths (b : Addr α ι) := (unpack b).length

theorem eval_in_limit [Fintype α] (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t) :
    LinearMap.range (evaluate Y) ≤ p.limit lengths (rows X) := by
  rintro _ ⟨l,rfl⟩
  apply Cubic.dual_mem_special p.ring (generated Y) (red Y) (red_ground Y)
    (p.move lengths (rows X)) (fun b => integral Y (unpack b)) _ l
  intro i
  have he : (fun b : Addr α ι => ((integral Y (unpack b)).val i : K)) =
      p.scale lengths (evalRow X i) := funext fun b => eval_word p X Y ht i (unpack b)
  rw [he]
  exact p.mem_move _ (Submodule.subset_span ⟨i,rfl⟩)

theorem eval_eq_limit [Fintype α] (sep : Separated Y)
    (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t) :
    LinearMap.range (evaluate Y) = p.limit lengths (rows X) := by
  apply Submodule.eq_of_le_of_finrank_le (eval_in_limit p X Y ht)
  rw [p.finrank_limit,LinearMap.finrank_range_of_inj
    (evaluate_injective Y sep (degree_vanish p X Y ht)),Subspace.dual_finrank_eq,
    fiber_rank Y sep]
  exact finrank_range_le_card _

variable [Finite α]

/-- Identify the closed evaluation space with the actual dual, then
project to any desired weights. This covers arbitrary finite index types,
including the empty subbatch. -/
theorem graded (sep : Separated Y)
    (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t)
    (l : Dual (ResidueField p.ring) (Fiber Y)) (d : ℕ → ResidueField p.ring) :
    ∃ g : Dual (ResidueField p.ring) (Fiber Y),
      ∀ w : List α, g (word Y w) = d w.length * l (word Y w) := by
  classical
  let _ := Fintype.ofFinite α
  have he := eval_eq_limit p X Y sep ht
  have hl : evaluate Y l ∈ p.limit lengths (rows X) := he ▸ mem_range_self _ _
  have hh := p.limit_fixed residue_surjective lengths (rows X) d _ hl
  rw [← he] at hh
  obtain ⟨g,hg⟩ := hh
  refine ⟨g,fun w => ?_⟩
  rcases lt_or_ge w.length (Fintype.card ι) with hw|hw
  · obtain ⟨i,rfl⟩ := packed hw
    exact congrFun hg i
  · rw [too_long Y sep (degree_vanish p X Y ht) hw,map_zero,map_zero,mul_zero]

theorem project (sep : Separated Y)
    (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t)
    (l : Dual (ResidueField p.ring) (Fiber Y)) (m : ℕ) :
    ∃ g : Dual (ResidueField p.ring) (Fiber Y),
      (∀ w : List α, w.length = m → g (word Y w) = l (word Y w)) ∧
      ∀ u ∈ rad Y ^ (m+1), g u = 0 := by
  obtain ⟨g,hg⟩ := graded p X Y sep ht l (fun d => if d = m then 1 else 0)
  refine ⟨g,fun w hw => ?_,kill Y g (m+1) ?_⟩
  · rw [hg,ite_eq_left hw,one_mul]
  · intro w hw
    rw [hg, ite_eq_right (by omega),zero_mul]

theorem grade_one (sep : Separated Y)
    (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t)
    (l : Dual (ResidueField p.ring) (Fiber Y)) :
    ∃ g : Dual (ResidueField p.ring) (Fiber Y),
      (∀ a, g (red Y (gen Y a)) = l (red Y (gen Y a))) ∧
      ∀ u ∈ rad Y ^ 2, g u = 0 := by
  obtain ⟨g,hg,h⟩ := project p X Y sep ht l 1
  exact ⟨g,fun a => by simpa using hg [a] rfl,h⟩

theorem grade_two (sep : Separated Y)
    (ht : ∀ a i, (Y a i : K) = p.incl (X a i) * p.t)
    (l : Dual (ResidueField p.ring) (Fiber Y)) :
    ∃ g : Dual (ResidueField p.ring) (Fiber Y),
      (∀ a b, g (red Y (gen Y a) * red Y (gen Y b)) =
        l (red Y (gen Y a) * red Y (gen Y b))) ∧
      ∀ u ∈ rad Y ^ 3, g u = 0 := by
  obtain ⟨g,hg,h⟩ := project p X Y sep ht l 2
  exact ⟨g,fun a b => by simpa using hg [a,b] rfl,h⟩

end PermR90P5Border.Bridge.Order
