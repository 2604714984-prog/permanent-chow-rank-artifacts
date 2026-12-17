module

public import PermR90P5Border.ComplementaryArcAnd14
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.KrullDimension.Basic

/-! Monomial diagrams, the equality case in the actual quotient ring, and the last split. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Five
open Module LinearMap

namespace Diagram

abbrev Shape := List (List ℕ)

/-- The slice at exponent i+1 is contained in the slice at i. Empty slices are padded. -/
def inside (a b : Shape) := a.all (fun x => b.contains x)

def stack (a b : Shape) : Shape :=
  a.map (0 :: ·) ++ b.map (fun x => x.modifyHead Nat.succ)

def layers : ℕ → ℕ → List Shape → List Shape
  := Nat.rec (motive := fun _ => ℕ → List Shape → List Shape) (fun _ _ => [[]])
    (fun _ prev budget pool =>
      (pool.filter (fun a => a.length ≤ budget)).flatMap fun a =>
        (prev (budget-a.length) (pool.filter (fun b => inside b a))).map (stack a))

def boxes (height budget : ℕ) : ℕ → List Shape
  := Nat.rec (motive := fun _ => List Shape) [[],[[]]] (fun _ => layers height budget)

def four := (boxes 4 4 4).filter (fun D => D.length == 4)
def five := (boxes 2 5 4).filter (fun D => D.length == 5)
def ten := (boxes 2 10 4).filter (fun D => D.length == 10)

def sf (D : Shape) := D.all (fun x => x.all (· ≤ 1))
def num (D : Shape) (i : ℕ) := (D.filter (fun x => x.sum == i)).length
def shallow (D : Shape) (k : ℕ) := D.all (fun x => x.sum ≤ k)
def high (D : Shape) := num D 2 + num D 3
def hist (D : Shape) := [num D 0, num D 1, num D 2, num D 3]

section
set_option maxRecDepth 8000
set_option maxHeartbeats 8000000

theorem four_count : four.length = 26 := by decide +kernel
theorem four_distinct : four.Nodup := by decide +kernel
theorem four_with_square : (four.filter (fun D => !sf D)).length = 16 := by decide +kernel
theorem four_cubic : (four.filter (fun D => !(shallow D 2))).length = 4 := by decide +kernel
theorem four_mixed : (four.filter (fun D => !sf D && shallow D 2)).length = 12 := by
  decide +kernel
theorem four_pair : (four.filter (fun D => sf D && !(shallow D 1))).length = 6 := by
  decide +kernel
theorem four_zero : (four.filter (fun D => shallow D 1)).length = 4 := by decide +kernel
theorem five_count : five.length = 13 := by decide +kernel
theorem ten_count : ten.length = 18 := by decide +kernel
theorem ten_distinct : ten.Nodup := by decide +kernel
theorem ten_quadratic : (ten.filter (fun D => hist D == [1,4,5,0])).length = 6 := by
  decide +kernel
theorem ten_cubic : (ten.filter (fun D => hist D == [1,4,4,1])).length = 12 := by
  decide +kernel

def counter : Shape :=
  [[0,0,0,0],[0,0,0,1],[0,0,1,0],[0,0,1,1],[0,1,0,0],[0,1,0,1],
   [0,1,1,0],[0,1,1,1],[1,0,0,0],[1,0,0,1]]

theorem counter_mem : counter ∈ ten := by decide +kernel
theorem counter_hist : hist counter = [1,4,4,1] := by decide +kernel

theorem not_all_quadratic : ¬ ∀ D ∈ ten, hist D = [1,4,5,0] := by
  intro h
  have := h _ counter_mem
  rw [counter_hist] at this
  contradiction

theorem five_check : five.all (fun D => sf D && shallow D 2 &&
    decide (3 ≤ num D 1 ∧ high D ≤ 1)) = true := by decide +kernel

theorem ten_check : ten.all (fun D => sf D && shallow D 3 &&
    decide (hist D = [1,4,5,0] ∨ hist D = [1,4,4,1])) = true := by decide +kernel

theorem four_check : four.all (fun D => !sf D || (shallow D 1 && (hist D == [1,3,0,0])) ||
    (hist D == [1,2,1,0])) = true := by decide +kernel

theorem five_info {D : Shape} (h : D ∈ five) :
    sf D = true ∧ shallow D 2 = true ∧ 3 ≤ num D 1 ∧ high D ≤ 1 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    List.all_eq_true.mp five_check D h

theorem ten_info {D : Shape} (h : D ∈ ten) :
    sf D = true ∧ shallow D 3 = true ∧ (hist D = [1,4,5,0] ∨ hist D = [1,4,4,1]) := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using
    List.all_eq_true.mp ten_check D h

theorem ten_high {D : Shape} (h : D ∈ ten) : high D = 5 := by
  have := (ten_info h).2.2
  simp [hist] at this
  unfold high
  omega

theorem four_info {D : Shape} (h : D ∈ four) (hs : sf D = true) :
    (shallow D 1 = true ∧ hist D = [1,3,0,0]) ∨ hist D = [1,2,1,0] := by
  simpa [hs] using List.all_eq_true.mp four_check D h


end

/-- Independent recursive definition of a lower set via successive exponent slices.
The remaining slices must be subdiagrams of the first one. -/
def Sliced (P : Shape → Prop) : ℕ → Shape → Prop
  := fun h => Nat.rec (motive := fun _ => (Shape → Prop) → Shape → Prop)
    (fun _ D => D = []) (fun _ prev Q D => ∃ a b, D = stack a b ∧ Q a ∧
      prev (fun x => Q x ∧ ∀ y ∈ x, y ∈ a) b) h P

def Lower (height : ℕ) : ℕ → Shape → Prop
  := Nat.rec (motive := fun _ => Shape → Prop) (fun D => D = [] ∨ D = [[]])
    (fun _ prev => Sliced prev height)

theorem stack_size (a b : Shape) : (stack a b).length = a.length + b.length := by
  simp [stack]

theorem inside_iff {a b : Shape} : inside a b = true ↔ ∀ y ∈ a, y ∈ b := by
  simp [inside]

theorem layer_complete {h budget : ℕ} {P : Shape → Prop} {pool : List Shape}
    (hp : ∀ a : Shape, a.length ≤ budget → P a → a ∈ pool)
    {D : Shape} (hd : D.length ≤ budget) (hs : Sliced P h D) :
    D ∈ layers h budget pool := by
  induction h generalizing P pool D budget with
  | zero =>
    change D = [] at hs
    subst D
    exact List.mem_singleton.mpr rfl
  | succ h ih =>
    change ∃ a b, D = stack a b ∧ P a ∧
      Sliced (fun x => P x ∧ ∀ y ∈ x, y ∈ a) h b at hs
    obtain ⟨a,b,rfl,ha,hb⟩ := hs
    rw [stack_size] at hd
    change _ ∈ (pool.filter (fun a => a.length ≤ budget)).flatMap (fun a =>
      (layers h (budget-a.length) (pool.filter (fun b => inside b a))).map (stack a))
    refine List.mem_flatMap.mpr ⟨a, List.mem_filter.mpr ⟨hp _ (by omega) ha,
      by simp; omega⟩, List.mem_map.mpr ⟨b, ih ?_ (by omega) hb, rfl⟩⟩
    intro x hx hxx
    exact List.mem_filter.mpr ⟨hp x (by omega) hxx.1, inside_iff.mpr hxx.2⟩

theorem boxes_complete {height budget n : ℕ} {D : Shape}
    (hd : D.length ≤ budget) (hs : Lower height n D) : D ∈ boxes height budget n := by
  induction n generalizing D with
  | zero =>
    change D = [] ∨ D = [[]] at hs
    change D ∈ [[],[[]]]
    simpa using hs
  | succ n ih => exact layer_complete (fun _ h s => ih h s) hd hs

theorem lower_four {D : Shape} (h : Lower 4 4 D) (size : D.length = 4) : D ∈ four :=
  List.mem_filter.mpr ⟨boxes_complete size.le h, by simp [size]⟩

theorem lower_five {D : Shape} (h : Lower 2 4 D) (size : D.length = 5) : D ∈ five :=
  List.mem_filter.mpr ⟨boxes_complete size.le h, by simp [size]⟩

theorem lower_ten {D : Shape} (h : Lower 2 4 D) (size : D.length = 10) : D ∈ ten :=
  List.mem_filter.mpr ⟨boxes_complete size.le h, by simp [size]⟩

theorem exponent_bound {D : Finset (Fin 4 → ℕ)} (h : ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D)
    (size : D.card = 4) {x : Fin 4 → ℕ} (hx : x ∈ D) (i : Fin 4) : x i < 4 := by
  classical
  let f := fun k : ℕ => Function.update x i k
  have hin : Function.Injective f := by
    intro a b hab
    simpa [f] using congrFun hab i
  have sub : (Finset.range (x i + 1)).image f ⊆ D := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    apply h x hx
    intro j
    by_cases hj : j = i
    · subst j
      simpa [f] using Nat.le_of_lt_succ (Finset.mem_range.mp ha)
    · simp [f,hj]
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ hin, Finset.card_range, size] at this
  omega


section Coordinates
open Finset

def Down {n : ℕ} (D : Finset (Fin n → ℕ)) := ∀ x ∈ D, ∀ y, y ≤ x → y ∈ D

def Slice {n : ℕ} (D : Finset (Fin (n+1) → ℕ)) (i : ℕ) :=
  (D.filter (fun x => x 0 = i)).image (fun x => Fin.tail x)

theorem mem_slice {n i : ℕ} {D : Finset (Fin (n+1) → ℕ)} {x : Fin n → ℕ} :
    x ∈ Slice D i ↔ Fin.cons i x ∈ D := by
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨h,rfl⟩ := mem_filter.mp hy
    simpa using h
  · intro hx
    exact mem_image.mpr ⟨Fin.cons i x,mem_filter.mpr ⟨hx,rfl⟩,by simp⟩

theorem slice_sub {n i j : ℕ} {D : Finset (Fin (n+1) → ℕ)} (h : Down D) (hij : i ≤ j) :
    Slice D j ⊆ Slice D i := by
  intro x hx
  apply mem_slice.mpr
  apply h _ (mem_slice.mp hx)
  intro a
  cases a using Fin.cases with
  | zero => exact hij
  | succ b => exact le_rfl

theorem slice_down {n : ℕ} {D : Finset (Fin (n+1) → ℕ)} (h : Down D) (i : ℕ) :
    Down (Slice D i) := by
  intro x hx y hy
  apply mem_slice.mpr
  apply h _ (mem_slice.mp hx)
  intro a
  cases a using Fin.cases with
  | zero => exact le_rfl
  | succ b => exact hy b

theorem slice_size {n : ℕ} (D : Finset (Fin (n+1) → ℕ)) (i : ℕ) :
    (Slice D i).card = (D.filter (fun x => x 0 = i)).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  have he' : Fin.tail x = Fin.tail y := he
  rw [← Fin.cons_self_tail x,← Fin.cons_self_tail y,he',(mem_filter.mp hx).2,(mem_filter.mp hy).2]

def Represents {n : ℕ} (D : Finset (Fin n → ℕ)) (L : Shape) :=
  L.length = D.card ∧ ∀ y, y ∈ L ↔ ∃ x ∈ D, List.ofFn x = y

theorem join_slices {n : ℕ} (D : Finset (Fin (n+1) → ℕ)) (h : Down D)
    (L : ℕ → Shape) (rep : ∀ i, Represents (Slice D i) (L i))
    (b k : ℕ) (P : Shape → Prop) (hP : ∀ i, b ≤ i → P (L i)) :
    ∃ B, Sliced P k B ∧ B.length = ∑ j ∈ Finset.range k, (L (b+j)).length ∧
      ∀ y, y ∈ B ↔ ∃ i < k, ∃ u ∈ L (b+i), i :: u = y := by
  induction k generalizing b P with
  | zero => exact ⟨[],rfl,by simp,by simp⟩
  | succ k ih =>
    have sub (i : ℕ) (hi : b+1 ≤ i) : ∀ y ∈ L i, y ∈ L b := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (rep i).2 y |>.mp hy
      exact ((rep b).2 _).mpr ⟨x,slice_sub h (by omega) hx,rfl⟩
    obtain ⟨B,hB,size,mem⟩ := ih (b+1) (fun x => P x ∧ ∀ y ∈ x, y ∈ L b)
      (fun i hi => ⟨hP i (by omega),sub i hi⟩)
    refine ⟨stack (L b) B,⟨_,_,rfl,hP b le_rfl,hB⟩,?_,?_⟩
    · rw [stack_size,size,sum_range_succ']
      rw [add_zero,add_comm (L b).length]
      congr 1
      exact sum_congr rfl fun i _ => by rw [show b+(i+1) = b+1+i by omega]
    intro y
    simp only [stack,List.mem_append,List.mem_map]
    constructor
    · rintro (⟨u,hu,rfl⟩|⟨v,hv,rfl⟩)
      · exact ⟨0,by omega,u,hu,rfl⟩
      · obtain ⟨i,hi,u,hu,rfl⟩ := (mem v).mp hv
        exact ⟨i+1,by omega,u,by rwa [show b+(i+1) = b+1+i by omega],rfl⟩
    · rintro ⟨_|i,hi,u,hu,rfl⟩
      · exact Or.inl ⟨u,hu,rfl⟩
      · exact Or.inr ⟨i::u,(mem _).mpr ⟨i,by omega,u,by
          rwa [show b+1+i = b+i.succ by omega],rfl⟩,rfl⟩


theorem represent {height n : ℕ} (D : Finset (Fin n → ℕ)) (h : Down D)
    (box : ∀ x ∈ D, ∀ j, x j < height) :
    ∃ L, Lower height n L ∧ Represents D L := by
  induction n with
  | zero =>
    by_cases he : D = ∅
    · subst D
      exact ⟨[],Or.inl rfl,by simp [Represents]⟩
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
    have he' : D = {x} := by
      ext y
      rw [Subsingleton.elim y x]
      simp [hx]
    subst D
    exact ⟨[[]],Or.inr rfl,by simp [Represents]⟩
  | succ n ih =>
    have smaller (i : ℕ) : ∀ x ∈ Slice D i, ∀ j, x j < height := by
      intro x hx j
      exact box _ (mem_slice.mp hx) j.succ
    choose L good rep using fun i => ih (Slice D i) (slice_down h i) (smaller i)
    obtain ⟨B,hB,size,mem⟩ := join_slices D h L rep 0 height (Lower height n) (fun i _ => good i)
    refine ⟨B,hB,?_,?_⟩
    · rw [size]
      symm
      have hm : Set.MapsTo (fun x : Fin (n+1) → ℕ => x 0) (↑D) (↑(Finset.range height)) :=
        fun x hx => mem_range.mpr (box x hx 0)
      rw [card_eq_sum_card_fiberwise hm]
      apply sum_congr rfl
      intro j _
      rw [zero_add,(rep j).1,slice_size]
    intro y
    rw [mem]
    simp only [zero_add]
    constructor
    · rintro ⟨i,hi,u,hu,rfl⟩
      obtain ⟨x,hx,rfl⟩ := ((rep i).2 _).mp hu
      exact ⟨_,mem_slice.mp hx,by rw [List.ofFn_succ]; rfl⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x 0,box x hx 0,List.ofFn (Fin.tail x),((rep _).2 _).mpr
        ⟨_,mem_slice.mpr ?_,rfl⟩,List.ofFn_succ.symm⟩
      simpa using hx

theorem arbitrary_four {D : Finset (Fin 4 → ℕ)} (h : Down D) (hc : D.card = 4) :
    ∃ L ∈ four, Represents D L := by
  obtain ⟨L,hl,rep⟩ := represent (height := 4) D h (fun _ hx => exponent_bound h hc hx)
  exact ⟨_,lower_four hl (rep.1.trans hc),rep⟩

theorem arbitrary_ten {D : Finset (Fin 4 → ℕ)} (h : Down D) (hc : D.card = 10)
    (hs : ∀ x ∈ D, ∀ i, x i < 2) : ∃ L ∈ ten, Represents D L ∧ high L = 5 := by
  obtain ⟨L,hl,rep⟩ := represent D h hs
  have ht := lower_ten hl (rep.1.trans hc)
  exact ⟨_,ht,rep,ten_high ht⟩

end Coordinates

end Diagram

section Local
variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

/-- Reduction of the diagonal annihilating polynomial. The lift is inside A. -/
theorem diagonal_nil {p : ℕ} (ev : A →+* (Fin p → R)) (hi : Function.Injective ev)
    (q : A →+* B) (x : A) (c : Fin p → A)
    (hc : ∀ i, ev (c i) i = ev x i) (hz : ∀ i, q (c i) = 0) : q x ^ p = 0 := by
  have hp : ∏ i, (x - c i) = 0 := by
    apply hi
    ext j
    rw [map_prod, map_zero, Finset.prod_apply, Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hc]
  simpa [map_prod, hz] using congrArg q hp

theorem idempotent_four {x : A} (h : x*x = x) (hn : x^4 = 0) : x = 0 := by
  rw [show 4 = 2+2 from rfl, pow_add, sq, h, h] at hn
  exact hn

theorem idempotent_complement {x : A} (h : x*x = x) : (1-x)*(1-x) = 1-x := by
  linear_combination h

theorem no_split (m : Ideal A) (hn : ∀ x ∈ m, x^4 = 0)
    (res : ∀ x : A, x*x = x → x ∈ m ∨ 1-x ∈ m)
    (x : A) (h : x*x = x) : x = 0 ∨ x = 1 := by
  rcases res x h with hx | hx
  · exact Or.inl (idempotent_four h (hn _ hx))
  · exact Or.inr (sub_eq_zero.mp (idempotent_four (idempotent_complement h) (hn _ hx))).symm

theorem nakayama_lift {M : Type*} [AddCommGroup M] [Module A M]
    (m : Ideal A) (N S : Submodule A M) (fg : N.FG) (hm : m ≤ Ring.jacobson A)
    (spanmod : N.map (m • N).mkQ = S.map (m • N).mkQ) : N = S :=
  Submodule.eq_of_map_mkQ_eq_map_mkQ_of_le_jacobson fg hm spanmod

theorem nakayama_stop (m N : Ideal A) (fg : N.FG) (hm : m ≤ Ring.jacobson A)
    (hs : N ≤ m*N) : N = ⊥ :=
  Submodule.eq_bot_of_le_smul_of_le_jacobson m N fg hs hm

theorem quotient_relation {ι : Type*} (m : Ideal A) (q : A →+* B) (hq : Function.Surjective q)
    (v : ι → A) (rel : ∀ u ∈ m, ∀ i, u * v i = 0) :
    ∀ u ∈ Ideal.map q m, ∀ i, u * q (v i) = 0 := by
  intro u hu i
  obtain ⟨x,hx,rfl⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp hu
  rw [← map_mul, rel x hx, map_zero]

theorem annihilate_span {ι : Type*} (v : ι → B) (u : B) (h : ∀ i, u * v i = 0)
    (y : B) (hy : y ∈ Ideal.span (Set.range v)) : u*y = 0 := by
  change y ∈ Submodule.span B (Set.range v) at hy
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact h i
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add,hx,hy,add_zero]
  | smul a x _ hx => rw [smul_eq_mul,mul_left_comm,hx,mul_zero]

theorem quotient_square_zero {ι : Type*} (m : Ideal A) (q : A →+* B)
    (hq : Function.Surjective q) (v : ι → A) (rel : ∀ u ∈ m, ∀ i, u * v i = 0)
    (gen : Ideal.map q m = Ideal.span (Set.range (q ∘ v))) :
    (Ideal.map q m)^2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [gen] at hy
  exact annihilate_span _ x (quotient_relation m q hq v rel x hx) y hy

theorem kill_pair (m : Ideal B) (hm : m^2 = ⊥) {x y : B} (hx : x ∈ m) (hy : y ∈ m) :
    x*y = 0 := by
  rw [sq] at hm
  exact Ideal.mul_le.mp hm.le x hx y hy

theorem kill_six (m : Ideal A) (q : A →+* B) (hq : Function.Surjective q)
    (v : Fin 4 → A) (rel : ∀ u ∈ m, ∀ i, u * v i = 0)
    (gen : Ideal.map q m = Ideal.span (Set.range (q ∘ v))) (i j : Fin 4) :
    q (v i) * q (v j) = 0 := by
  apply kill_pair _ (quotient_square_zero m q hq v rel gen)
  · rw [gen]; exact Ideal.subset_span ⟨i,rfl⟩
  · rw [gen]; exact Ideal.subset_span ⟨j,rfl⟩

theorem nil_jacobson (m : Ideal A) {p : ℕ} (hn : ∀ y ∈ m, y ^ p = 0) : m ≤ Ring.jacobson A :=
  le_trans (show m ≤ nilradical A from fun y hy => (mem_nilradical).mpr ⟨p,hn y hy⟩)
    (nilradical_le_jacobson A)

theorem nil_chain (K : Type*) [Field K] [Algebra K A] [FiniteDimensional K A]
    [IsNoetherianRing A] (m : Ideal A) (hm : m ≤ Ring.jacobson A)
    (k : ℕ) (N : Ideal A) (hd : finrank K (N.restrictScalars K) ≤ k) :
    m ^ k * N = ⊥ := by
  induction k generalizing N with
  | zero =>
    have h : N = ⊥ := Submodule.restrictScalars_injective K A A
      (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd))
    simp [h]
  | succ k ih =>
    by_cases he : N ≤ m * N
    · rw [nakayama_stop m N (IsNoetherian.noetherian N) hm he]
      simp
    rw [pow_succ,mul_assoc]
    apply ih
    by_contra! h
    have eq := Submodule.eq_of_le_of_finrank_le
      (show (m*N).restrictScalars K ≤ N.restrictScalars K from Ideal.mul_le_right)
      (hd.trans h)
    exact he (Submodule.restrictScalars_injective K A A eq).ge

theorem ideal_nil (K : Type*) [Field K] [Algebra K A] [FiniteDimensional K A]
    [IsNoetherianRing A] (m : Ideal A) {p : ℕ} (hn : ∀ y ∈ m, y ^ (p+1) = 0)
    (hd : finrank K (m.restrictScalars K) ≤ p) : m ^ (p+1) = ⊥ := by
  rw [pow_succ]
  exact nil_chain K m (nil_jacobson m hn) p m hd

end Local

section Graph
variable {K : Type*} [Field K]

abbrev Row := Fin 20
abbrev Col := Fin 5
abbrev GraphMap (K : Type*) := Col → Row → K

def delta (K : Type*) [Field K] (z r : Row) : K := if r = z then 1 else 0

def oneSkew (X : GraphMap K) (i : Col) (a : Row) :=
  ∀ r s, delta K a r * X i s = delta K a s * X i r

def twoSkew (X : GraphMap K) (i j : Col) (a b : Row) :=
  ∀ r s, delta K a r * X i s + delta K b r * X j s =
    delta K a s * X i r + delta K b s * X j r

theorem one_support {X : GraphMap K} {i : Col} {a r : Row} (h : oneSkew X i a)
    (ha : r ≠ a) : X i r = 0 := by simpa [delta,ha] using h a r

theorem two_support {X : GraphMap K} {i j : Col} {a b r : Row} (h : twoSkew X i j a b)
    (hab : a ≠ b) (ha : r ≠ a) (hb : r ≠ b) : X i r = 0 ∧ X j r = 0 := by
  exact ⟨by simpa [delta,hab,ha,hb] using h a r,
    by simpa [delta,Ne.symm hab,ha,hb] using h b r⟩

theorem two_equal {X : GraphMap K} {i j : Col} {a b : Row} (h : twoSkew X i j a b)
    (hab : a ≠ b) : X i b = X j a := by
  simpa [delta,hab,Ne.symm hab] using h a b

theorem cross_arm {X : GraphMap K} {i j : Col} {a b c d : Row}
    (h : twoSkew X i j a b) (k : twoSkew X i j c d)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (r : Row) : X i r = 0 ∧ X j r = 0 := by
  by_cases ha : r = a
  · subst r; exact two_support k hcd hac had
  by_cases hb : r = b
  · subst r; exact two_support k hcd hbc hbd
  exact two_support h hab ha hb

/-- Number the four outer corners 0,1,2,3. All twenty rows remain in the equations. -/
theorem cross_zero (X : GraphMap K) (a : oneSkew X 0 0) (b : oneSkew X 0 1)
    (h : twoSkew X 1 2 0 1) (k : twoSkew X 1 2 2 3)
    (v : twoSkew X 3 4 0 2) (w : twoSkew X 3 4 1 3) : X = 0 := by
  funext i r
  have u := cross_arm h k (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r
  have t := cross_arm v w (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) r
  fin_cases i
  · by_cases hr : r = 0
    · subst r; exact one_support b (by decide)
    · exact one_support a hr
  · exact u.1
  · exact u.2
  · exact t.1
  · exact t.2

open Finset

theorem common_neighbor (M : Finset (Finset Col)) (hm : M.card ≤ 2) (i j : Col) :
    ∃ r : Col, r ≠ i ∧ r ≠ j ∧ {i,r} ∉ M ∧ {j,r} ∉ M := by
  classical
  by_contra! h
  let S : Finset Col := univ \ {i,j}
  let f (r : Col) : Finset Col := if {i,r} ∈ M then {i,r} else {j,r}
  have sub : S.image f ⊆ M := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    simp [S] at hr
    unfold f
    split
    · assumption
    · exact h r hr.1 hr.2 (by assumption)
  have inj : Set.InjOn f S := by
    intro x hx y _ he
    have hx' : x ≠ i ∧ x ≠ j := by simpa [S] using hx
    have hmem : x ∈ f x := by unfold f; split <;> simp
    rw [he] at hmem
    unfold f at hmem
    split at hmem <;> simpa [hx'.1,hx'.2] using hmem
  have hsize := card_le_card sub
  rw [card_image_of_injOn inj] at hsize
  have small : ({i,j} : Finset Col).card ≤ 2 := by
    exact (card_insert_le i {j}).trans (by simp)
  have big : S.card = 5 - ({i,j} : Finset Col).card := by
    simp [S,card_sdiff_of_subset]
  omega

def AxisEq (X : GraphMap K) (z : Col ↪ Row) (M : Finset (Finset Col)) :=
  ∀ i j, i ≠ j → {i,j} ∉ M → twoSkew X i j (z j) (z i)

theorem axis_common {X : GraphMap K} {z : Col ↪ Row} {M : Finset (Finset Col)}
    (h : AxisEq X z M) (hm : M.card ≤ 2) (i j : Col) : X i (z i) = X j (z j) := by
  obtain ⟨r,hi,hj,mi,mj⟩ := common_neighbor M hm i j
  exact (two_equal (h i r hi.symm mi) (z.injective.ne hi)).trans
    (two_equal (h j r hj.symm mj) (z.injective.ne hj)).symm

theorem axis_support {X : GraphMap K} {z : Col ↪ Row} {M : Finset (Finset Col)}
    (h : AxisEq X z M) (hm : M.card ≤ 2) (i : Col) (r : Row) (hr : r ≠ z i) :
    X i r = 0 := by
  obtain ⟨j,hj,_,mj,_⟩ := common_neighbor M hm i i
  by_cases e : r = z j
  · subst r
    obtain ⟨k,hi,hk,mk,_⟩ := common_neighbor M hm i j
    exact (two_support (h i k hi.symm mk) (z.injective.ne hi)
      (z.injective.ne hk.symm) hr).1
  exact (two_support (h i j hj.symm mj) (z.injective.ne hj) e hr).1

theorem axis_kernel {X : GraphMap K} {z : Col ↪ Row} {M : Finset (Finset Col)}
    (hm : M.card ≤ 2) : AxisEq X z M ↔ ∃ t : K, ∀ i r, X i r = t * delta K (z i) r := by
  constructor
  · intro h
    refine ⟨X 0 (z 0),fun i r => ?_⟩
    by_cases hr : r = z i
    · subst r; simpa [delta] using axis_common h hm i 0
    · simp [delta,hr,axis_support h hm i r hr]
  · rintro ⟨t,ht⟩ i j _ _ r s
    simp only [ht]
    ring

theorem graph_dimension (K : Type*) [Field K] : finrank K (GraphMap K) = 100 := by
  simp [GraphMap, Row, Col, Module.finrank_pi_fintype]

end Graph

section KernelRank
variable {K Y : Type*} [Field K] [AddCommGroup Y] [Module K Y]

theorem cross_rank (L : GraphMap K →ₗ[K] Y) (h : ∀ X ∈ ker L, X = 0) :
    finrank K (range L) = 100 := by
  have hk : ker L = ⊥ := eq_bot_iff.mpr h
  have hr := L.finrank_range_add_finrank_ker
  rw [hk, finrank_bot, Nat.add_zero, graph_dimension] at hr
  exact hr

theorem axis_rank (L : GraphMap K →ₗ[K] Y) (z : Col ↪ Row) (M : Finset (Finset Col))
    (hm : M.card ≤ 2) (h : ∀ X, X ∈ ker L ↔ AxisEq X z M) :
    finrank K (range L) = 99 := by
  let v : GraphMap K := fun i => delta K (z i)
  have hn : v ≠ 0 := by
    intro he
    have := congrFun (congrFun he 0) (z 0)
    simp [v,delta] at this
  have hk : ker L = Submodule.span K {v} := by
    ext X
    rw [h,axis_kernel hm, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t, (show X = t • v by funext i r; exact ht i r).symm⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t, fun _ _ => rfl⟩
  have hr := L.finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hn,graph_dimension] at hr
  omega
end KernelRank

section Constants
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K U]

theorem constants_le (π : U →ₗ[K] V) (C : Submodule K U) :
    finrank K C ≤ finrank K (range (π.domRestrict C)) + finrank K (ker π) := by
  rw [← restricted_rank π C]
  exact Nat.add_le_add_left (Submodule.finrank_mono inf_le_right) _

theorem constants_equality (π : U →ₗ[K] V) (C : Submodule K U) :
    finrank K C = finrank K (range (π.domRestrict C)) + finrank K (ker π) ↔ ker π ≤ C := by
  rw [← restricted_rank π C, Nat.add_left_cancel_iff]
  constructor
  · intro hd
    have h : C ⊓ ker π = ker π := Submodule.eq_of_le_of_finrank_le inf_le_right hd.ge
    exact inf_eq_right.mp h
  · intro h
    rw [inf_eq_right.mpr h]

theorem bound72 {p s : ℕ} (π : U →ₗ[K] V) (C : Submodule K U)
    (hc : finrank K C = 10*p) (hk : finrank K (ker π) = (p-1)*s) :
    10*p ≤ finrank K (range (π.domRestrict C)) + (p-1)*s := by
  rw [← hc, ← hk]
  exact constants_le π C

theorem equality72 (π : U →ₗ[K] V) (C : Submodule K U)
    (hc : finrank K C = 50) (hk : finrank K (ker π) = 44)
    (hr : finrank K (range (π.domRestrict C)) = 6) : ker π ≤ C := by
  apply (constants_equality π C).mp
  omega

theorem four_to_five (E F W : Submodule K U) (h : E ≤ F) (he : finrank K E = 40)
    (hf : finrank K F = 50) (hz : E ⊓ W = ⊥) : hit F W ≤ 10 := by
  have hew : hit E W = 0 := by simp [hit,hz]
  have := leak_hit E W
  have := leak_hit F W
  have := leak_mono W h
  omega
end Constants

theorem s_cases {s l : ℕ} (h : 10 ≤ s) (h' : s ≤ l) (hl : l ≤ 11) :
    s = 10 ∨ s = 11 := by omega

theorem c0_bound {p s c : ℕ} (hp : 1 ≤ p) (hs : s ≤ 11)
    (h : 10*p ≤ c+(p-1)*s) : 11-p ≤ c := by
  have := Nat.mul_le_mul_left (p-1) hs
  omega

theorem c0_four {s c : ℕ} (hs : s ≤ 11) (h : 40 ≤ c+3*s) : 7 ≤ c := by omega

theorem c0_five {s c : ℕ} (hs : s ≤ 11) (h : 50 ≤ c+4*s) : 6 ≤ c := by omega

theorem equality_branch {p s c : ℕ} (hp : p = 4 ∨ p = 5) (hs : s ≤ 11)
    (h : 10*p ≤ c+(p-1)*s) (small : c < 7) :
    p = 5 ∧ s = 11 ∧ c = 6 ∧ 10*p = c+(p-1)*s := by
  rcases hp with rfl | rfl <;> omega

theorem rank_gap {r c : ℕ} (hc : 7 ≤ c) (res : r+c ≤ 10) : r < 4 := by omega

theorem deleted_edge_gap {r s l : ℕ} (hs : 10 ≤ s) (hl : l ≤ 11)
    (res : r+s ≤ l) : r < 3 := by omega

theorem square_budget {s l a : ℕ} (hs : 10 ≤ s) (hl : l ≤ 11)
    (ha : 9 ≤ a) (res : a+s ≤ l) : False := by omega

theorem full_budget {s l a : ℕ} (hs : s = 11) (hl : l ≤ 11)
    (res : a+s ≤ l) : a = 0 := by omega

/-- In a single-column mixed matrix, a forbidden diagonal and symmetry kill the entire column. -/
theorem column_zero {A : Type*} [CommRing A] (c : Col) (v : Col → A)
    (diag : v c = 0)
    (sym : ∀ j k, (if j = c then v k else 0) = (if k = c then v j else 0)) :
    ∀ j, v j = 0 := by
  intro j
  by_cases h : j = c
  · exact h.symm ▸ diag
  · simpa [h] using sym c j

theorem relation81 {A : Type*} [CommRing A] (m : Ideal A) (c : Col)
    (X : Fin 4 → Col → A) (cancel : ∀ a : A, 2*a = 0 → a = 0)
    (diag : ∀ u ∈ m, ∀ i, 2*(u*X i c) = 0)
    (sym : ∀ u ∈ m, ∀ i j k,
      (if j = c then 2*(u*X i k) else 0) = (if k = c then 2*(u*X i j) else 0)) :
    ∀ u ∈ m, ∀ i j, u*X i j = 0 := by
  intro u hu i j
  exact cancel _ (column_zero c (fun k => 2*(u*X i k)) (diag u hu i) (sym u hu i) j)

open Diagram

theorem ordinary_five {D : Shape} (hd : D ∈ five) {y : ℕ}
    (basis : shallow D 2 = true → y ≤ 10*high D) : y ≤ 10 := by
  obtain ⟨_,hs,_,hh⟩ := five_info hd
  have := basis hs
  omega

theorem ordinary_ten {D : Shape} (hd : D ∈ ten) {v : ℕ}
    (basis : shallow D 3 = true → v ≤ 10*high D) : v ≤ 50 := by
  have := basis (ten_info hd).2.1
  rw [ten_high hd] at this
  exact this

theorem special_five {v loss y : ℕ} (h4 : v = 0) (mono : 40 ≤ loss+v)
    (h5 : loss+y = 50) : y ≤ 10 := by omega

theorem force90 (s : Split 5 10) (hy : s.y ≤ 10) (hl : 10 ≤ rightLoss s) :
    s.u = 90 ∧ rightLoss s = 10 := by
  have := s.forward
  have := right_budget s
  omega

theorem force60 (s : Split 5 10) (hl : 10 ≤ leftLoss s) : 60 ≤ s.v := by
  have := s.backward
  have := left_budget s
  omega

theorem clash {c : ℕ} (lo : 60 ≤ c) (hi : c ≤ 50) : False := by omega

theorem final_split (s : Split 5 10) (hl : 10 ≤ leftLoss s) (hr : 10 ≤ rightLoss s)
    (hy : s.y ≤ 10) (basis : rightLoss s = 10 → ∃ D ∈ ten,
      shallow D 3 = true → s.v ≤ 10*high D) : False := by
  obtain ⟨D,hd,hb⟩ := basis (force90 s hy hr).2
  exact clash (force60 s hl) (ordinary_ten hd hb)


/-- The data needed from the complete symmetric cube in the equality branch.
Only graph coordinates descend to the smaller algebra. -/
structure FourQuotient (A B : Type) [CommRing A] [CommRing B] (y : ℕ) where
  m : Ideal A
  q : A →+* B
  onto : Function.Surjective q
  c : Col
  X : Fin 4 → Col → A
  cancel : ∀ a : A, 2*a = 0 → a = 0
  diag : ∀ u ∈ m, ∀ i, 2*(u*X i c) = 0
  sym : ∀ u ∈ m, ∀ i j k,
    (if j = c then 2*(u*X i k) else 0) = (if k = c then 2*(u*X i j) else 0)
  gen : Ideal.map q m = Ideal.span (Set.range (fun i => q (X i c)))
  hitFour : ℕ
  loss : ℕ
  cube : (Ideal.map q m)^2 = ⊥ → hitFour = 0
  mono : 40 ≤ loss + hitFour
  rankFive : loss + y = 50

theorem four_quotient_bound {A B : Type} [CommRing A] [CommRing B] {y : ℕ}
    (d : FourQuotient A B y) : y ≤ 10 := by
  have rel := relation81 d.m d.c d.X d.cancel d.diag d.sym
  have hz := quotient_square_zero d.m d.q d.onto (fun i => d.X i d.c)
    (fun u hu i => rel u hu i d.c) d.gen
  exact special_five (d.cube hz) d.mono d.rankFive

structure LowBatch (A B : Type) [CommRing A] [CommRing B] where
  cut : Split 5 10
  left : 10 ≤ leftLoss cut
  right : 10 ≤ rightLoss cut
  s : ℕ
  c : ℕ
  floorS : 10 ≤ s
  pureLoss : s ≤ leftLoss cut
  projection : 50 ≤ c + 4*s
  regular : 7 ≤ c → ∃ D ∈ five, shallow D 2 = true → cut.y ≤ 10*high D
  equality : s = 11 → c = 6 → FourQuotient A B cut.y
  complement : rightLoss cut = 10 → ∃ D ∈ ten, shallow D 3 = true → cut.v ≤ 10*high D

theorem low_batch_impossible {A B : Type} [CommRing A] [CommRing B] (d : LowBatch A B)
    (low : leftLoss d.cut ≤ 11) : False := by
  apply final_split d.cut d.left d.right _ d.complement
  by_cases h : 7 ≤ d.c
  · obtain ⟨D,hd,hb⟩ := d.regular h
    exact ordinary_five hd hb
  · obtain ⟨_,hs,hc,_⟩ := equality_branch (p := 5) (Or.inr rfl)
      (d.pureLoss.trans low) d.projection (by omega)
    exact four_quotient_bound (d.equality hs hc)

structure ArcData (A B : Type) [CommRing A] [CommRing B] where
  split : Split 7 8
  shadow : FibreBound split.x split.y
  selectFive : leftLoss split ≤ 11 ∨ rightLoss split ≤ 11 →
    {d : LowBatch A B // leftLoss d.cut ≤ 11}

theorem exclude15 {A B : Type} [CommRing A] [CommRing B] (d : ArcData A B) : False := by
  obtain ⟨s,h⟩ := d.selectFive (seven_eight d.split d.shadow)
  exact low_batch_impossible s h

def HasArc : Prop := ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B), Nonempty (ArcData A B)

theorem no_arc : ¬ HasArc := by
  rintro ⟨A,B,ha,hb,⟨d⟩⟩
  exact exclude15 d

theorem reduction16 {b : ℕ} (upper : b ≤ 16) (arc : b ≤ 15 → HasArc) : b = 16 := by
  have : ¬ b ≤ 15 := no_arc ∘ arc
  omega

end PermR90P5Border.Five
