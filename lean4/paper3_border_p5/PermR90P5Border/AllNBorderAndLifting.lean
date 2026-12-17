module

public import PermR90P5Border.AllNTangentRigidity
public import PermR90P5Border.Artinian60gt50
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Coeff

/-! Kneser averaging, budget inequalities and maps on rank loci. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border
namespace Expansion
open Finset LinearMap Module

variable {X : Type*} [Fintype X]

abbrev Vec (X : Type*) := X → ℚ

def dot (u v : Vec X) : ℚ := ∑ i, u i * v i

theorem dot_sym (u v : Vec X) : dot u v = dot v u := by simp [dot,mul_comm]

theorem dot_add (u v w : Vec X) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,sum_add_distrib]

theorem dot_sub (u v w : Vec X) : dot (u-v) w = dot u w - dot v w := by
  simp [dot,sub_mul,sum_sub_distrib]

theorem dot_mul (a : ℚ) (u v : Vec X) : dot (a • u) v = a * dot u v := by
  simp [dot,mul_sum,mul_assoc]

theorem dot_nonneg (u : Vec X) : 0 ≤ dot u u :=
  sum_nonneg fun _ _ => mul_self_nonneg _

theorem dot_pos {u : Vec X} (h : u ≠ 0) : 0 < dot u u := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,mem_univ i,mul_self_pos.mpr hi⟩

def duality (V : Submodule ℚ (Vec X)) : V →ₗ[ℚ] Dual ℚ V where
  toFun v := {
    toFun := fun w => dot v.val w.val
    map_add' := by intro a b; simp [dot,mul_add,sum_add_distrib]
    map_smul' := by intro c a; simp [dot,mul_sum,mul_left_comm] }
  map_add' := by intro a b; ext; exact dot_add _ _ _
  map_smul' := by intro c a; ext; exact dot_mul _ _ _

theorem orthogonal_split (V : Submodule ℚ (Vec X)) (u : Vec X) :
    ∃ v ∈ V, ∀ w ∈ V, dot (u-v) w = 0 := by
  have hi : Function.Injective (duality V) := by
    rw [← ker_eq_bot,eq_bot_iff]
    intro v hv
    change v = 0
    apply Subtype.ext
    by_contra h
    exact (dot_pos h).ne' (LinearMap.congr_fun (mem_ker.mp hv) v)
  have sur := (injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℚ) (V := V)).symm).mp hi
  let f : Dual ℚ V := {
    toFun := fun w => dot u w.val
    map_add' := by intro a b; simp [dot,mul_add,sum_add_distrib]
    map_smul' := by intro c a; simp [dot,mul_sum,mul_left_comm] }
  obtain ⟨v,hv⟩ := sur f
  refine ⟨v.val,v.property,fun w hw => ?_⟩
  rw [dot_sub]
  exact sub_eq_zero.mpr (LinearMap.congr_fun hv ⟨w,hw⟩).symm

theorem pythagoras (v w : Vec X) (h : dot w v = 0) :
    dot (v+w) (v+w) = dot v v + dot w w := by
  simp only [dot_add]
  rw [dot_sym v (v+w),dot_sym w (v+w),dot_add,dot_add,dot_sym v w,h]
  ring

theorem filtration_step (D : Vec X →ₗ[ℚ] Vec X) (sym : ∀ x y, dot (D x) y = dot x (D y))
    (U V : Submodule ℚ (Vec X)) (hu : U ≤ V) (hc : (fun _ => 1) ∈ U)
    (stable : ∀ u ∈ U, D u ∈ U) (r a : ℚ) (ha : a^2 ≤ r^2)
    (tri : ∀ v ∈ V, D v - a • v ∈ U)
    (prev : ∀ u ∈ U, ∑ i, u i = 0 → dot (D u) (D u) ≤ r^2 * dot u u)
    (x : Vec X) (hx : x ∈ V) (hz : ∑ i, x i = 0) :
    dot (D x) (D x) ≤ r^2 * dot x x := by
  obtain ⟨v,hv,orth⟩ := orthogonal_split U x
  let w := x-v
  have he : x = v+w := (add_sub_cancel ..).symm
  have hw : w ∈ V := V.sub_mem hx (hu hv)
  have hzero : ∑ i, v i = 0 := by
    have := orth _ hc
    simpa [dot,sum_sub_distrib,hz] using this
  have eig : D w = a • w := by
    have hn : D w - a • w ∈ U := tri w hw
    have horth (t) (ht : t ∈ U) : dot (D w - a • w) t = 0 := by
      rw [dot_sub,sym,dot_mul,show dot w (D t) = 0 from orth _ (stable _ ht),
        show dot w t = 0 from orth _ ht]
      ring
    by_contra h
    exact (dot_pos (sub_ne_zero.mpr h)).ne' (horth _ hn)
  rw [he,map_add,eig,pythagoras v w (orth _ hv),
    pythagoras (D v) _ (by rw [dot_mul,show dot w (D v) = 0 from orth _ (stable _ hv),mul_zero]),
    dot_mul,dot_sym w (a • w),dot_mul,mul_add,← mul_assoc,← sq]
  exact add_le_add (prev _ hv hzero) (mul_le_mul_of_nonneg_right ha (dot_nonneg w))

section Kneser
abbrev Level (n d : ℕ) := {s : Finset (Fin n) // s.card = d}
variable {n d : ℕ}

theorem level_size (n d : ℕ) : Fintype.card (Level n d) = n.choose d := by
  simp [Level,Fintype.card_finset_len]

def subsetVec (d : ℕ) (S : Finset (Fin n)) : Vec (Level n d) :=
  fun a => if S ⊆ a.val then 1 else 0

def adjacency (n d : ℕ) : Vec (Level n d) →ₗ[ℚ] Vec (Level n d) where
  toFun v a := ∑ b : Level n d, if Disjoint a.val b.val then v b else 0
  map_add' v w := by funext a; simp [ite_add_zero,sum_add_distrib]
  map_smul' c v := by funext a; simp [mul_sum,mul_ite]

theorem adjacency_sym (u v : Vec (Level n d)) :
    dot (adjacency n d u) v = dot u (adjacency n d v) := by
  simp only [dot,adjacency,coe_mk,AddHom.coe_mk,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp [ite_mul,mul_ite,disjoint_comm]

def degree (n d i : ℕ) := (n-d-i).choose (d-i)

theorem count_disjoint (a : Level n d) (S : Finset (Fin n)) (hs : S.card ≤ d)
    (ha : Disjoint a.val S) :
    (univ.filter (fun b : Level n d => Disjoint a.val b.val ∧ S ⊆ b.val)).card =
    degree n d S.card := by
  have sub : S ⊆ a.valᶜ := by
    intro x hx
    exact mem_compl.mpr (fun h => disjoint_left.mp ha h hx)
  have eq : (univ.filter (fun b : Level n d => Disjoint a.val b.val ∧ S ⊆ b.val)).card =
      ((a.valᶜ \ S).powersetCard (d-S.card)).card := by
    apply card_bij (fun b _ => b.val \ S)
    · intro b hb
      obtain ⟨hd,hb⟩ := (mem_filter.mp hb).2
      refine mem_powersetCard.mpr ⟨?_,by rw [card_sdiff_of_subset hb,b.property]⟩
      intro x hx
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_compl.mpr (fun h => disjoint_left.mp hd h h₁),h₂⟩
    · intro b hb c hc h
      apply Subtype.ext
      rw [← sdiff_union_of_subset (mem_filter.mp hb).2.2,h,
        sdiff_union_of_subset (mem_filter.mp hc).2.2]
    · intro t ht
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
      have dis : Disjoint t S := disjoint_left.mpr fun _ hx => (mem_sdiff.mp (ht hx)).2
      have hc' : (t ∪ S).card = d := by rw [card_union_of_disjoint dis,hc]; omega
      refine ⟨⟨t ∪ S,hc'⟩,mem_filter.mpr ⟨mem_univ _,?_,subset_union_right⟩,?_⟩
      · apply disjoint_left.mpr
        intro x hx hy
        rcases mem_union.mp hy with h | h
        · exact mem_compl.mp (mem_sdiff.mp (ht h)).1 hx
        · exact disjoint_left.mp ha hx h
      · change (t ∪ S) \ S = t
        ext x
        simp only [mem_sdiff,mem_union]
        have h : x ∈ t → x ∉ S := fun hx => disjoint_left.mp dis hx
        tauto
  rw [eq,card_powersetCard,card_sdiff_of_subset sub,card_compl,a.property,Fintype.card_fin]
  rfl

theorem adjacency_subset (a : Level n d) (S : Finset (Fin n)) (hs : S.card ≤ d) :
    adjacency n d (subsetVec d S) a =
      (degree n d S.card : ℚ) * (if Disjoint a.val S then 1 else 0) := by
  change (∑ b : Level n d, if Disjoint a.val b.val then (if S ⊆ b.val then (1 : ℚ) else 0)
    else 0) = _
  simp only [← ite_and,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_cases ha : Disjoint a.val S
  · rw [count_disjoint a S hs ha,ite_eq_left ha,mul_one]
  have h : univ.filter (fun b : Level n d => Disjoint a.val b.val ∧ S ⊆ b.val) = ∅ := by
    ext b
    exact iff_of_false (fun hb => ha ((mem_filter.mp hb).2.1.mono_right
      (mem_filter.mp hb).2.2)) (by simp)
  simp [h,ha]

theorem mobius (a : Level n d) (S : Finset (Fin n)) :
    (if Disjoint a.val S then (1 : ℚ) else 0) =
      ∑ t ∈ S.powerset, (-1)^t.card * subsetVec d t a := by
  let f := fun i => if i ∈ a.val then (1 : ℚ) else 0
  have hp (T : Finset (Fin n)) : ∏ i ∈ T, f i = subsetVec d T a := by
    by_cases h : T ⊆ a.val
    · rw [subsetVec,ite_eq_left h]
      exact prod_eq_one fun i hi => by simp [f,h hi]
    · obtain ⟨i,hi,hn⟩ := not_subset.mp h
      rw [subsetVec,ite_eq_right h]
      exact prod_eq_zero hi (by simp [f,hn])
  have he : (if Disjoint a.val S then (1 : ℚ) else 0) = ∏ i ∈ S, (1-f i) := by
    by_cases h : Disjoint a.val S
    · rw [ite_eq_left h]
      exact (prod_eq_one fun i hi => by simp [f,disjoint_left.mp h.symm hi]).symm
    · obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp h
      rw [ite_eq_right h]
      exact (prod_eq_zero hs (by simp [f,hi])).symm
  rw [he,prod_sub (fun _ => 1) f]
  simp [hp]

def flag (n d i : ℕ) : Submodule ℚ (Vec (Level n d)) :=
  Submodule.span ℚ {v | ∃ S, S.card ≤ i ∧ v = subsetVec d S}

theorem generator_mem {i : ℕ} (S : Finset (Fin n)) (hs : S.card ≤ i) :
    subsetVec d S ∈ flag n d i := Submodule.subset_span ⟨S,hs,rfl⟩

theorem flag_incl {i j : ℕ} (h : i ≤ j) : flag n d i ≤ flag n d j := by
  apply Submodule.span_le.mpr
  rintro _ ⟨S,hs,rfl⟩
  exact generator_mem _ (hs.trans h)

theorem one_mem (n d i : ℕ) : (fun _ => 1) ∈ flag n d i := by
  have he : subsetVec d (∅ : Finset (Fin n)) = fun _ => 1 := by funext a; simp [subsetVec]
  rw [← he]
  exact generator_mem _ (by simp)

def eigen (n d i : ℕ) : ℚ := degree n d i * (-1)^i

theorem mod_lower {i : ℕ} (hi : i+1 ≤ d) (S : Finset (Fin n)) (hs : S.card ≤ i+1) :
    adjacency n d (subsetVec d S) - eigen n d (i+1) • subsetVec d S ∈ flag n d i := by
  let f := fun t : Finset (Fin n) => ((-1 : ℚ)^t.card) • subsetVec d t
  have expand : adjacency n d (subsetVec d S) =
      (degree n d S.card : ℚ) • ∑ t ∈ S.powerset, f t := by
    funext a
    rw [adjacency_subset a S (hs.trans hi),mobius]
    simp [Finset.sum_apply,f]
  rw [expand]
  rcases hs.eq_or_lt with he | hl
  · rw [← add_sum_erase _ _ (show S ∈ S.powerset by simp),smul_add,add_sub_right_comm]
    have heq : (degree n d S.card : ℚ) • f S = eigen n d (i+1) • subsetVec d S := by
      unfold f eigen
      rw [smul_smul,he]
    rw [heq,sub_self,zero_add]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro t ht
    obtain ⟨hnt,hst⟩ := mem_erase.mp ht
    have hlt := card_lt_card ((mem_powerset.mp hst).ssubset_of_ne hnt)
    exact Submodule.smul_mem _ _ (generator_mem t (by omega))
  · refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (generator_mem S (by omega)))
    exact Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _
      (generator_mem t ((card_le_card (mem_powerset.mp ht)).trans (by omega)))

theorem triangular {i : ℕ} (hi : i+1 ≤ d) (v : Vec (Level n d)) (hv : v ∈ flag n d (i+1)) :
    adjacency n d v - eigen n d (i+1) • v ∈ flag n d i := by
  induction hv using Submodule.span_induction with
  | mem x hx => obtain ⟨S,hs,rfl⟩ := hx; exact mod_lower hi S hs
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add,smul_add,add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul,smul_comm (eigen n d (i+1)),← smul_sub]
    exact Submodule.smul_mem _ c hx

theorem flag_zero {v : Vec (Level n d)} (hv : v ∈ flag n d 0) :
    ∃ a : ℚ, v = fun _ => a := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S,hs,rfl⟩ := hx
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
    exact ⟨1,by funext a; simp [subsetVec]⟩
  | zero => exact ⟨0,rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,rfl⟩
  | smul c x _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨c*a,rfl⟩

theorem constant_image (n d : ℕ) :
    adjacency n d (fun _ => 1) = fun _ => (degree n d 0 : ℚ) := by
  funext a
  have he : subsetVec d (∅ : Finset (Fin n)) = fun _ => 1 := by funext x; simp [subsetVec]
  simpa [he] using adjacency_subset a ∅ (by simp)

theorem flag_stable {i : ℕ} (hi : i ≤ d) (v : Vec (Level n d)) (hv : v ∈ flag n d i) :
    adjacency n d v ∈ flag n d i := by
  cases i with
  | zero =>
    obtain ⟨a,rfl⟩ := flag_zero hv
    rw [show (fun _ : Level n d => a) = a • (fun _ => (1 : ℚ)) by funext x; simp,
      map_smul,constant_image]
    apply Submodule.smul_mem
    have hh := (flag n d 0).smul_mem (degree n d 0 : ℚ) (one_mem n d 0)
    rw [show (degree n d 0 : ℚ) • (fun _ : Level n d => (1 : ℚ)) =
      (fun _ => (degree n d 0 : ℚ)) by funext x; simp] at hh
    exact hh
  | succ i =>
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ hv)).mp
      (flag_incl (Nat.le_succ i) (triangular hi v hv))

theorem flag_complete (v : Vec (Level n d)) : v ∈ flag n d d := by
  have he : v = ∑ a : Level n d, v a • subsetVec d a.val := by
    funext b
    have hh (a : Level n d) : a.val ⊆ b.val ↔ a = b :=
      ⟨fun h => Subtype.ext (eq_of_subset_of_card_le h (b.property.trans a.property.symm).le),
       fun h => by rw [h]⟩
    simp [Finset.sum_apply,subsetVec,hh]
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (generator_mem _ a.property.le)

theorem even_degree (h : n = 2*d) {i : ℕ} (hi : i ≤ d) : degree n d i = 1 := by
  unfold degree
  rw [show n-d-i = d-i by omega,Nat.choose_self]

theorem odd_degree (h : n = 2*d+1) {i : ℕ} (hi : i ≤ d) : degree n d i = d+1-i := by
  unfold degree
  rw [show n-d-i = d+1-i by omega,← Nat.choose_symm (by omega : d-i ≤ d+1-i),
    show d+1-i-(d-i) = 1 by omega,Nat.choose_one_right]

def rho (n d : ℕ) : ℚ := d / ((n-d : ℕ) : ℚ)
def radius (n d : ℕ) : ℚ := rho n d * degree n d 0

theorem rho_bounds (hd : 0 < d) (h : d = n/2) : 0 < rho n d ∧ rho n d ≤ 1 := by
  have hp : 0 < ((n-d : ℕ) : ℚ) := by exact_mod_cast (show 0 < n-d by omega)
  unfold rho
  rw [div_le_one hp]
  exact ⟨by positivity,by exact_mod_cast (show d ≤ n-d by omega)⟩

theorem radius_bound (hd : 0 < d) (h : d = n/2) {i : ℕ} (hi : i+1 ≤ d) :
    eigen n d (i+1)^2 ≤ radius n d ^ 2 := by
  rw [eigen,mul_pow,← pow_mul, Nat.mul_comm (i+1),pow_mul]
  norm_num
  rcases (show n = 2*d ∨ n = 2*d+1 by omega) with he | he
  · rw [even_degree he hi,radius,even_degree he (Nat.zero_le d),rho,
      show n-d = d by omega,div_self (by positivity)]
    norm_num
  · rw [odd_degree he hi,radius,odd_degree he (Nat.zero_le d),Nat.sub_zero,rho,
      show n-d = d+1 by omega,div_mul_cancel₀ _ (by positivity)]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
      (show d+1-(i+1) ≤ d by omega)) _

theorem kneser_spectrum (hd : 0 < d) (h : d = n/2)
    (v : Vec (Level n d)) (hz : ∑ a, v a = 0) :
    dot (adjacency n d v) (adjacency n d v) ≤ radius n d ^ 2 * dot v v := by
  have step (i : ℕ) (hi : i ≤ d) (x : Vec (Level n d)) (hx : x ∈ flag n d i)
      (h0 : ∑ a, x a = 0) :
      dot (adjacency n d x) (adjacency n d x) ≤ radius n d ^ 2 * dot x x := by
    induction i generalizing x with
    | zero =>
      obtain ⟨c,rfl⟩ := flag_zero hx
      have hn : ((n.choose d : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega : d ≤ n)).ne'
      rw [sum_const,card_univ,level_size,nsmul_eq_mul] at h0
      obtain rfl := (mul_eq_zero.mp h0).resolve_left hn
      simp [show (fun _ : Level n d => (0 : ℚ)) = 0 from rfl,dot]
    | succ i ih =>
      exact filtration_step _ adjacency_sym (flag n d i) (flag n d (i+1))
        (flag_incl (Nat.le_succ i)) (one_mem _ _ _) (flag_stable (by omega))
        _ _ (radius_bound hd h hi) (triangular hi) (ih (by omega)) x hx h0
  exact step d le_rfl v (flag_complete v) hz

def average (n d : ℕ) : Vec (Level n d) →ₗ[ℚ] Vec (Level n d) :=
  (degree n d 0 : ℚ)⁻¹ • adjacency n d

theorem degree_pos (h : d = n/2) : 0 < (degree n d 0 : ℚ) := by
  unfold degree
  exact_mod_cast Nat.choose_pos (by omega : d-0 ≤ n-d-0)

theorem average_energy (hd : 0 < d) (h : d = n/2) (v : Vec (Level n d)) (hz : ∑ a, v a = 0) :
    dot (average n d v) (average n d v) ≤ rho n d ^ 2 * dot v v := by
  have hp := degree_pos h
  rw [average,LinearMap.smul_apply,dot_mul,dot_sym,dot_mul,← mul_assoc,← sq,inv_pow,
    inv_mul_le_iff₀ (by positivity)]
  have hs := kneser_spectrum hd h v hz
  rw [radius,mul_pow,mul_comm (rho n d ^ 2),mul_assoc] at hs
  exact hs

theorem average_const (h : d = n/2) :
    average n d (fun _ => 1) = fun _ => 1 := by
  rw [average,LinearMap.smul_apply,constant_image]
  funext a
  exact inv_mul_cancel₀ (degree_pos h).ne'

theorem average_sum (h : d = n/2) (v : Vec (Level n d)) : ∑ a, average n d v a = ∑ a, v a := by
  have he : dot (average n d v) (fun _ => 1) = dot v (average n d (fun _ => 1)) := by
    rw [average,LinearMap.smul_apply,LinearMap.smul_apply,dot_mul,adjacency_sym,
        dot_sym v (_ • _),dot_mul,dot_sym _ v]
  rw [average_const h] at he
  simpa [dot] using he

end Kneser

section Tensor
def mass (v : Vec X) := ∑ x, v x

def centered (v : Vec X) : Vec X :=
  v - (mass v / Fintype.card X) • (fun _ => (1 : ℚ))

theorem mass_center (hp : 0 < (Fintype.card X : ℚ)) (v : Vec X) :
    mass (centered v) = 0 := by
  unfold centered
  simp only [mass,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one,sum_sub_distrib,
    sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp.ne',sub_self]

theorem variance (hp : 0 < (Fintype.card X : ℚ)) (v : Vec X) :
    dot (centered v) (centered v) = dot v v - mass v ^ 2 / Fintype.card X := by
  have h : dot (fun _ => 1) (centered v) = 0 := by simpa [dot,mass] using mass_center hp v
  unfold centered at *
  rw [dot_sub,dot_mul,h,mul_zero,sub_zero,dot_sym,dot_sub,dot_mul]
  rw [show dot (fun _ => 1) v = mass v by simp [dot,mass]]
  ring

def Energy (D : Vec X →ₗ[ℚ] Vec X) (r : ℚ) :=
  ∀ v, mass v = 0 → dot (D v) (D v) ≤ r^2 * dot v v

structure Markov (D : Vec X →ₗ[ℚ] Vec X) (r : ℚ) : Prop where
  pos : 0 < (Fintype.card X : ℚ)
  fixed : D (fun _ => 1) = fun _ => 1
  conserve : ∀ v, mass (D v) = mass v
  bound : r^2 ≤ 1
  contract : Energy D r

variable {D : Vec X →ₗ[ℚ] Vec X} {r : ℚ}

theorem center_commute (h : Markov D r) (v : Vec X) :
    centered (D v) = D (centered v) := by
  rw [centered,centered,map_sub,map_smul,h.fixed,h.conserve]

theorem variance_bound (h : Markov D r) (v : Vec X) :
    dot (D v) (D v) - mass v ^ 2 / Fintype.card X ≤
    r^2 * (dot v v - mass v ^ 2 / Fintype.card X) := by
  have ht := h.contract (centered v) (mass_center h.pos v)
  rwa [← center_commute h, variance h.pos, variance h.pos,h.conserve] at ht

theorem nonexpanding (h : Markov D r) (v : Vec X) : dot (D v) (D v) ≤ dot v v := by
  have hb := variance_bound h v
  rw [← variance h.pos] at hb
  have hl := hb.trans (mul_le_of_le_one_left (dot_nonneg _) h.bound)
  rw [variance h.pos] at hl
  linarith

def horizontal (D : Vec X →ₗ[ℚ] Vec X) : Vec (X × X) →ₗ[ℚ] Vec (X × X) where
  toFun f p := D (fun j => f (p.1,j)) p.2
  map_add' f g := by
    funext p
    exact congrFun (map_add D (fun j => f (p.1,j)) (fun j => g (p.1,j))) p.2
  map_smul' c f := by
    funext p
    exact congrFun (map_smul D c (fun j => f (p.1,j))) p.2

def transpose (X : Type*) : Vec (X × X) →ₗ[ℚ] Vec (X × X) where
  toFun v p := v (p.2,p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def twice (D : Vec X →ₗ[ℚ] Vec X) :=
  (transpose X).comp ((horizontal D).comp ((transpose X).comp (horizontal D)))

def row (v : Vec (X × X)) (i : X) : Vec X := fun j => v (i,j)

def marg (v : Vec (X × X)) : Vec X := fun i => mass (row v i)

theorem mass_rows (v : Vec (X × X)) : mass (marg v) = mass v := by
  simp [marg,mass,row,Fintype.sum_prod_type]

theorem dot_rows (v : Vec (X × X)) : ∑ i, dot (row v i) (row v i) = dot v v := by
  simp [dot,row,Fintype.sum_prod_type]

theorem dot_swap (v : Vec (X × X)) :
    dot (transpose X v) (transpose X v) = dot v v :=
  Equiv.sum_comp (Equiv.prodComm X X) (fun p => v p * v p)

theorem second_marg (D : Vec X →ₗ[ℚ] Vec X) (v : Vec (X × X)) :
    marg (transpose X (horizontal D (transpose X v))) = D (marg v) := by
  have eq : marg v = ∑ i, row (transpose X v) i := by
    funext j
    rw [Finset.sum_apply]
    rfl
  rw [eq,map_sum]
  funext j
  rw [Finset.sum_apply]
  rfl

theorem row_energy (h : Markov D r) (v : Vec (X × X)) :
    dot (horizontal D v) (horizontal D v) - dot (marg v) (marg v) / Fintype.card X ≤
    r^2 * (dot v v - dot (marg v) (marg v) / Fintype.card X) := by
  have ht := sum_le_sum (s := univ) (fun i _ => variance_bound h (row v i))
  simp only [sum_sub_distrib,← mul_sum,div_eq_mul_inv,← sum_mul,sq] at ht
  rw [← dot_rows v,← dot_rows (horizontal D v)]
  simp only [div_eq_mul_inv,sq]
  exact ht

theorem horiz_contract (h : Markov D r) (v : Vec (X × X)) :
    dot (horizontal D v) (horizontal D v) ≤ dot v v := by
  rw [← dot_rows,← dot_rows v]
  exact sum_le_sum (fun i _ => nonexpanding h (row v i))

theorem horiz_mass (h : Markov D r) (v : Vec (X × X)) :
    marg (horizontal D v) = marg v := funext fun i => h.conserve (row v i)

theorem swap_mass (v : Vec (X × X)) : mass (transpose X v) = mass v :=
  Equiv.sum_comp (Equiv.prodComm X X) v


def residual (v : Vec (X × X)) : Vec (X × X) :=
  fun p => centered (row v p.1) p.2

theorem residual_energy (hp : 0 < (Fintype.card X : ℚ)) (v : Vec (X × X)) :
    dot (residual v) (residual v) = dot v v - dot (marg v) (marg v) / Fintype.card X := by
  rw [← dot_rows,← dot_rows v]
  change ∑ i, dot (centered (row v i)) (centered (row v i)) = _
  simp_rw [variance hp, sum_sub_distrib, div_eq_mul_inv,← sum_mul]
  simp only [marg,dot,sq]

theorem residual_commute (D : Vec X →ₗ[ℚ] Vec X) (u : Vec (X × X)) :
    residual (transpose X (horizontal D (transpose X u))) =
      transpose X (horizontal D (transpose X (residual u))) := by
  have he (j : X) : row (transpose X (residual u)) j =
      row (transpose X u) j - (Fintype.card X : ℚ)⁻¹ • marg u := by
    funext i
    change u (i,j) - (marg u i / Fintype.card X) * 1 =
      u (i,j) - (Fintype.card X : ℚ)⁻¹ * marg u i
    rw [mul_one,div_eq_inv_mul]
  ext ⟨i,j⟩
  change D (row (transpose X u) j) i -
    (marg (transpose X (horizontal D (transpose X u))) i / Fintype.card X) * 1 =
      D (row (transpose X (residual u)) j) i
  rw [he,map_sub,map_smul,second_marg]
  simp [div_eq_inv_mul]

theorem tensor_energy (h : Markov D r) : Energy (twice D) r := by
  intro v hv
  let u := transpose X v
  let w := transpose X (horizontal D (transpose X u))
  have hw : marg w = D (marg u) := second_marg D u
  have hz : mass (marg u) = 0 := by rw [mass_rows,swap_mass,hv]
  have hm := h.contract (marg u) hz
  have hu := row_energy h w
  have hw' : dot (residual w) (residual w) ≤ dot (residual u) (residual u) := by
    unfold w
    rw [residual_commute,dot_swap]
    exact (horiz_contract h _).trans_eq (dot_swap _)
  rw [residual_energy h.pos,residual_energy h.pos] at hw'
  rw [hw] at hu hw'
  have hx := div_le_div_of_nonneg_right hm h.pos.le
  rw [mul_div_assoc] at hx
  change dot (transpose X (horizontal D w)) (transpose X (horizontal D w)) ≤ _
  rw [dot_swap,← dot_swap v]
  change _ ≤ r^2 * dot u u
  linarith only [hu,hx,mul_le_mul_of_nonneg_left hw' (sq_nonneg r)]

theorem tensor_markov (h : Markov D r) : Markov (twice D) r := by
  refine ⟨?_,?_,?_,h.bound,tensor_energy h⟩
  · rw [Fintype.card_prod,Nat.cast_mul]; exact mul_pos h.pos h.pos
  · have hh : horizontal D (fun _ => 1) = fun _ => 1 :=
      funext fun p => congrFun h.fixed p.2
    simp only [twice,comp_apply,hh,transpose,coe_mk,AddHom.coe_mk]
  · intro v
    have hh (f : Vec (X × X)) : mass (horizontal D f) = mass f := by
      rw [← mass_rows,horiz_mass h,mass_rows]
    rw [twice,comp_apply,comp_apply,comp_apply,swap_mass,hh,swap_mass,hh]

end Tensor

section Density
variable [DecidableEq X]

def ind (s : Finset X) : Vec X := fun i => if i ∈ s then 1 else 0

theorem mass_ind (s : Finset X) : mass (ind s) = s.card := by
  simp [mass,ind]

theorem dot_ind (s : Finset X) : dot (ind s) (ind s) = s.card := by
  rw [← mass_ind]
  apply sum_congr rfl
  intro i _
  simp [ind]

theorem cauchy_support (v : Vec X) (t : Finset X) (h : ∀ i ∉ t, v i = 0) :
    mass v ^ 2 ≤ (t.card : ℚ) * dot v v := by
  have he : ∑ i, ind t i * v i = mass v := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ t <;> simp [ind,hi,h i]
  have hc := sum_mul_sq_le_sq_mul_sq univ (ind t) v
  rw [he] at hc
  rw [← dot_ind]
  simpa only [dot,sq] using hc

def density (r x : ℚ) := x / (x+r^2*(1-x))

theorem support_bound {D : Vec X →ₗ[ℚ] Vec X} {r : ℚ} (h : Markov D r)
    (s t : Finset X) (ht : ∀ i ∉ t, D (ind s) i = 0) (hs : 0 < s.card) :
    (s.card : ℚ) * Fintype.card X ≤
      t.card * ((s.card : ℚ) + r^2 * (Fintype.card X - (s.card : ℚ))) := by
  have hc := cauchy_support _ t ht
  rw [h.conserve,mass_ind] at hc
  have hv := variance_bound h (ind s)
  rw [dot_ind,mass_ind] at hv
  have hp := h.pos
  field_simp at hv
  apply le_of_mul_le_mul_left _ (show 0 < (s.card : ℚ) by positivity)
  linarith only [mul_le_mul_of_nonneg_right hc hp.le,
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℚ) t.card)]

theorem density_bound {D : Vec X →ₗ[ℚ] Vec X} {r : ℚ} (h : Markov D r)
    (s t : Finset X) (ht : ∀ i ∉ t, D (ind s) i = 0) (hs : 0 < s.card) :
    density r (s.card / (Fintype.card X : ℚ)) ≤ t.card / (Fintype.card X : ℚ) := by
  have hp := h.pos
  have hz : 0 ≤ 1 - s.card / (Fintype.card X : ℚ) := by
    rw [sub_nonneg,div_le_one hp]; exact_mod_cast card_le_univ s
  unfold density
  rw [div_le_iff₀ (by positivity)]
  field_simp
  linarith only [support_bound h s t ht hs]

theorem density_mono {r x y : ℚ} (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 ≤ x) (hxy : x ≤ y) :
    density r x ≤ density r y := by
  have hd (z : ℚ) (hz : 0 ≤ z) : 0 < z + r^2*(1-z) := by
    have : r^2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg hz (sub_nonneg.mpr this)]
  unfold density
  rw [div_le_div_iff₀ (hd _ hx) (hd _ (hx.trans hxy))]
  nlinarith [mul_le_mul_of_nonneg_left hxy (sq_nonneg r)]

variable {n d : ℕ}

theorem kneser_markov (hd : 0 < d) (h : d = n/2) :
    Markov (average n d) (rho n d) := by
  have ⟨h1,h2⟩ := rho_bounds hd h
  refine ⟨?_,average_const h,average_sum h,by nlinarith,average_energy hd h⟩
  rw [level_size]
  exact_mod_cast Nat.choose_pos (by omega : d ≤ n)

abbrev Boards (n d : ℕ) := Level n d × Level n d

def Covers (s t : Finset (Boards n d)) : Prop :=
  ∀ a ∈ s, ∀ b : Boards n d, Disjoint b.1.val a.1.val → Disjoint b.2.val a.2.val → b ∈ t

theorem twice_support {s t : Finset (Boards n d)} (hc : Covers s t)
    (p : Boards n d) (hp : p ∉ t) : twice (average n d) (ind s) p = 0 := by
  simp only [twice,comp_apply,transpose,horizontal,average,LinearMap.smul_apply,
    adjacency,coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro a _
  split
  · rename_i ha
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro b _
    split
    · rename_i hb
      exact ite_eq_right (fun hx => hp (hc (a,b) hx p ha hb))
    · rfl
  · rfl

theorem double_expansion (hd : 0 < d) (h : d = n/2)
    {s t : Finset (Boards n d)} (hc : Covers s t) (hs : 0 < s.card) :
    density (rho n d) (s.card / (n.choose d : ℚ)^2) ≤ t.card / (n.choose d : ℚ)^2 := by
  have := density_bound (tensor_markov (kneser_markov hd h)) s t (twice_support hc) hs
  simpa only [Boards,Fintype.card_prod,level_size,Nat.cast_mul,sq] using this

end Density


section Lower
variable {n d : ℕ}

theorem degree_ratio (hd : 0 < d) (h : d = n/2) :
    (degree n d 0 : ℚ)⁻¹ * degree n d 1 = rho n d := by
  rcases (show n = 2*d ∨ n = 2*d+1 by omega) with he | he
  · rw [even_degree he (Nat.zero_le d),even_degree he hd,rho, show n-d = d by omega,
      div_self (by positivity)]
    norm_num
  · rw [odd_degree he (Nat.zero_le d),odd_degree he hd,rho, show n-d = d+1 by omega,
      Nat.add_sub_cancel,Nat.sub_zero,div_eq_inv_mul]

theorem degree_one (hd : 0 < d) (h : d = n/2) (i : Fin n) (a : Level n d) :
    average n d (subsetVec d {i}) a = rho n d * (1-subsetVec d {i} a) := by
  rw [average,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
    adjacency_subset a {i} (by rw [card_singleton]; omega),card_singleton,← mul_assoc,degree_ratio hd h]
  by_cases hi : i ∈ a.val <;> simp [subsetVec,hi]

theorem attained (hd : 0 < d) (h : d = n/2) :
    ∃ v : Vec (Level n d), v ≠ 0 ∧ mass v = 0 ∧ average n d v = -rho n d • v := by
  have hc : 0 < Fintype.card (Level n d) := by
    rw [level_size]; exact Nat.choose_pos (by omega)
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp hc
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < a.val.card by rw [a.property]; exact hd)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < a.valᶜ.card by
    rw [card_compl,Fintype.card_fin,a.property]; omega)
  let v := subsetVec d {i} - subsetVec d {j}
  have he : average n d v = -rho n d • v := by
    funext x
    rw [show v = _ from rfl,map_sub,Pi.sub_apply,degree_one hd h,degree_one hd h]
    simp [v]; ring
  refine ⟨v,?_,?_,he⟩
  · intro hz
    have := congrFun hz a
    simp [v,subsetVec,hi,mem_compl.mp hj] at this
  · have hm := (kneser_markov hd h).conserve v
    rw [he] at hm
    simp only [mass, Pi.smul_apply,smul_eq_mul,← mul_sum] at hm
    have hpos := (rho_bounds hd h).1
    unfold mass
    exact (mul_eq_zero.mp (show (rho n d+1)*(∑ i, v i) = 0 by linarith)).resolve_left
      (by positivity)

def C (n d : ℕ) := n.choose d
def M (n d : ℕ) := (n-1).choose d
def small (n d : ℕ) := (d^2-1)/n
def closed (n : ℕ) := 2*M n (n/2) + 2*small n (n/2)

theorem binomial_ratio (hn : 5 ≤ n) (d : ℕ) :
    M n d * n = C n d * (n-d) := by
  simpa [M,C,Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.choose_mul_succ_eq (n-1) d

theorem middle_pos (h : d = n/2) : 0 < C n d := Nat.choose_pos (by omega)

theorem small_area (hn : 5 ≤ n) (h : d = n/2) : n * small n d < d^2 := by
  have := Nat.div_mul_le_self (d^2-1) n
  have hd : 0 < d := by omega
  have : 0 < d^2 := by positivity
  unfold small
  rw [mul_comm]
  omega

theorem small_quarter (hn : 5 ≤ n) (h : d = n/2) : 4*small n d ≤ n := by
  have h1 := small_area hn h
  have h2 : 2*d ≤ n := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  nlinarith [Nat.mul_self_le_mul_self h2]

theorem choose_increasing {a b m : ℕ} (h : a ≤ b) (hb : b ≤ m/2) :
    m.choose a ≤ m.choose b := by
  induction h with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem separation (hn : 5 ≤ n) (h : d = n/2) : M n d + (n-1) ≤ C n d := by
  have ht := choose_increasing (m := n-1) (a := 1) (b := d-1) (by omega) (by omega)
  rw [Nat.choose_one_right] at ht
  have he := Nat.choose_succ_succ' (n-1) (d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
  unfold M C
  omega

theorem split_room (hn : 5 ≤ n) (h : d = n/2) : M n d + 2*small n d ≤ C n d := by
  have := small_quarter hn h
  have := separation hn h
  omega

theorem density_at (hn : 5 ≤ n) (h : d = n/2) :
    density (rho n d) ((d : ℚ)/n) = (M n d : ℚ)/C n d := by
  have hc := middle_pos h
  have hd : 0 < d := by omega
  have hp : 0 < n-d := by omega
  have he : (M n d : ℚ)*n = (C n d : ℚ)*(↑(n-d : ℕ)) := by
    exact_mod_cast binomial_ratio hn d
  have hu : ((n-d : ℕ) : ℚ) = (n : ℚ)-d := Nat.cast_sub (by omega)
  have eq : (M n d : ℚ)/C n d = (↑(n-d : ℕ) : ℚ)/n := by
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm _ (C n d : ℚ)]
    exact he
  rw [eq,density,rho]
  have hl : 0 ≤ 1 - (d : ℚ)/n := by
    rw [sub_nonneg,div_le_one (by positivity)]; exact_mod_cast (show d ≤ n by omega)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp
  rw [hu]
  ring

/-- Left and right budgets are for one partition. x and y are actual board families. -/
structure Cut (n d m t a : ℕ) where
  x : Finset (Boards n d)
  y : Finset (Boards n d)
  shadow : Covers x y
  right : ℕ
  complement : C n d ^ 2 ≤ x.card + right
  capRight : right + t*C n d ≤ (M n d+t)*C n d + a
  capLeft : y.card + t*C n d + (M n d+t)*C n d ≤ m*C n d + a

variable {m t a : ℕ}

theorem cut_input (u : Cut n d m t a) :
    C n d ^ 2 ≤ u.x.card + M n d*C n d + a := by
  have he := u.capRight
  rw [add_mul] at he
  have := u.complement
  omega


def inputDensity (n d a : ℕ) : ℚ := max 0 ((d : ℚ)/n - a/(C n d : ℚ)^2)

theorem cut_input_general (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t a) :
    inputDensity n d a ≤ u.x.card/(C n d : ℚ)^2 := by
  have hc := middle_pos h
  have hx := cut_input u
  have he := binomial_ratio hn d
  rw [Nat.mul_sub] at he
  have he' : M n d * n + C n d * d = C n d * n := by
    have := Nat.mul_le_mul_left (C n d) (by omega : d ≤ n)
    omega
  apply max_le (by positivity)
  rw [sub_le_iff_le_add,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show d*C n d^2 ≤ (u.x.card+a)*n by
    linarith only [Nat.mul_le_mul_right n hx,congrArg (fun z => z*C n d) he'])

theorem cut_output_general (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t a) :
    density (rho n d) (inputDensity n d a) ≤ u.y.card/(C n d : ℚ)^2 := by
  have hd : 0 < d := by omega
  obtain ⟨hr,hr'⟩ := rho_bounds hd h
  apply (density_mono hr hr' (le_max_left _ _) (cut_input_general hn h u)).trans
  by_cases hp : 0 < u.x.card
  · exact double_expansion hd h u.shadow hp
  · rw [Nat.eq_zero_of_le_zero (by omega : u.x.card ≤ 0),Nat.cast_zero,zero_div,density,zero_div]
    positivity

theorem optimized (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t a) :
    (M n d : ℚ) + 2*t +
      ((C n d : ℚ) * density (rho n d) (inputDensity n d a) - a/(C n d : ℚ)) ≤ m := by
  have hc := middle_pos h
  have hv := cut_output_general hn h u
  have hy := (le_div_iff₀ (by positivity)).mp hv
  have hb : (u.y.card : ℚ) + (t : ℚ)*C n d + ((M n d : ℚ)+t)*C n d ≤ (m : ℚ)*C n d + (a : ℚ) := by
    exact_mod_cast u.capLeft
  field_simp
  linarith only [hb,hy]

theorem optimized_ceil (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t a) :
    (M n d : ℤ) + 2*t +
      ⌈(C n d : ℚ) * density (rho n d) (inputDensity n d a) - a/(C n d : ℚ)⌉ ≤ m := by
  rw [add_comm,← le_sub_iff_add_le,Int.ceil_le]
  push_cast
  linarith only [optimized hn h u]

theorem cut_lower (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t 0) :
    (d : ℚ)/n ≤ u.x.card/(C n d : ℚ)^2 := by
  have hc := middle_pos h
  have hx := cut_input u
  have he := binomial_ratio hn d
  rw [Nat.mul_sub] at he
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he' : M n d * n + C n d * d = C n d * n := by
    have := Nat.mul_le_mul_left (C n d) (by omega : d ≤ n)
    omega
  exact_mod_cast (show d*C n d^2 ≤ u.x.card*n by
    linarith only [Nat.mul_le_mul_right n hx,congrArg (fun z => z*C n d) he'])

theorem cut_output (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t 0) :
    M n d*C n d ≤ u.y.card := by
  have hd : 0 < d := by omega
  have hc := middle_pos h
  have hlo := cut_lower hn h u
  have hp : 0 < u.x.card := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,zero_div] at hlo
    exact (not_lt.mpr hlo) (by positivity)
  obtain ⟨hr,hr'⟩ := rho_bounds hd h
  have hu := (density_mono hr hr' (by positivity) hlo).trans (double_expansion hd h u.shadow hp)
  rw [density_at hn h] at hu
  change (M n d : ℚ)/C n d ≤ u.y.card/(C n d : ℚ)^2 at hu
  field_simp at hu
  exact_mod_cast hu

theorem closed_from_cut (hn : 5 ≤ n) (h : d = n/2) (u : Cut n d m t 0) :
    2*M n d + 2*t ≤ m := by
  apply Nat.le_of_mul_le_mul_right _ (middle_pos h)
  have hb := u.capLeft
  have hy := cut_output hn h u
  linarith

theorem lower_all (hn : 5 ≤ n) (base : C n (n/2) ≤ m)
    (data : ∀ t, t ≤ n → M n (n/2) + 2*t ≤ m → n*t < (n/2)^2 →
      Nonempty (Cut n (n/2) m t 0)) : closed n ≤ m := by
  have := small_quarter hn rfl
  obtain ⟨u⟩ := data _ (by exact show small n (n/2) ≤ n by omega)
    ((split_room hn rfl).trans base) (small_area hn rfl)
  exact closed_from_cut hn rfl u
end Lower


section Ten
/-- Row lengths five through ten after sorting. -/
def boards10 (b c d e f g : ℕ) :=
  b.choose 5 + 5*c.choose 5 + 15*d.choose 5 + 35*e.choose 5 + 70*f.choose 5 + 126*g.choose 5

theorem boards10_max {b c d e f g : ℕ}
    (hs : g ≤ f ∧ f ≤ e ∧ e ≤ d ∧ d ≤ c ∧ c ≤ b) (ha : 5*b+c+d+e+f+g ≤ 40) :
    boards10 b c d e f g ≤ 56 := by
  have bound (x k : ℕ) (h : x ≤ k) : x.choose 5 ≤ k.choose 5 := Nat.choose_le_choose _ h
  unfold boards10
  have hf := bound f 4 (by omega)
  have hg := bound g 4 (by omega)
  by_cases hb : b ≤ 5
  · have h1 := bound b 5 hb
    have h2 := bound c 5 (by omega)
    have h3 := bound d 5 (by omega)
    have h4 := bound e 5 (by omega)
    norm_num [Nat.choose] at hf hg h1 h2 h3 h4
    omega
  have hh := bound e 4 (by omega)
  by_cases hb' : b ≤ 6
  · have h1 := bound b 6 hb'
    have h2 := bound c 6 (by omega)
    have h3 := bound d 5 (by omega)
    norm_num [Nat.choose] at hf hg hh h1 h2 h3
    omega
  have h3 := bound d 4 (by omega)
  by_cases hb'' : b ≤ 7
  · have h1 := bound b 7 hb''
    have h2 := bound c 5 (by omega)
    norm_num [Nat.choose] at hf hg hh h1 h2 h3
    omega
  have h1 := bound b 8 (by omega)
  have h2 := bound c 4 (by omega)
  norm_num [Nat.choose] at hf hg hh h1 h2 h3
  omega

theorem boards10_attain : boards10 8 0 0 0 0 0 = 56 ∧ boards10 5 5 5 5 0 0 = 56 := by
  decide

theorem even_shadow {n d : ℕ} (hd : 0 < d) (h : n = 2*d)
    {s t : Finset (Boards n d)} (hc : Covers s t) : s.card ≤ t.card := by
  by_cases hs : 0 < s.card
  · have hh : d = n/2 := by omega
    have hb := support_bound (tensor_markov (kneser_markov hd hh)) s t (twice_support hc) hs
    rw [rho, show n-d = d by omega,div_self (by positivity),one_pow,one_mul,
        add_sub_cancel] at hb
    have hp := (tensor_markov (kneser_markov hd hh)).pos
    exact_mod_cast (le_of_mul_le_mul_right hb hp)
  · omega

theorem even_cut {n d m t a : ℕ} (hd : 0 < d) (h : n = 2*d) (u : Cut n d m t a) :
    C n d ^ 2 + 2*t*C n d ≤ m*C n d + 2*a := by
  have := even_shadow hd h u.shadow
  have := cut_input u
  have := u.capLeft
  linarith

theorem ten_rational {m : ℕ} (u : Cut 10 5 m 4 56) : (2336 : ℚ)/9 ≤ m := by
  have he := even_cut (by decide) (by decide) u
  rw [show C 10 5 = 252 by decide] at he
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (show 2336 ≤ m*9 by omega)

theorem ten_gap : (259 : ℚ) < 2336/9 ∧ (2336 : ℚ)/9 ≤ 260 := by norm_num

theorem ten_lower {m : ℕ} (u : Cut 10 5 m 4 56) : 260 ≤ m := by
  have ht : (259 : ℚ) < m := ten_gap.1.trans_le (ten_rational u)
  exact_mod_cast ht

theorem gap9 {m : ℕ} (u : Cut 10 5 m 4 56) : G 9 < m :=
  lt_of_lt_of_le (by decide) (ten_lower u)

theorem nine_to_ten {r m : ℕ} (h : r ≤ G 9) (u : Cut 10 5 m 4 56) : r < m :=
  h.trans_lt (gap9 u)

theorem ten_closed : closed 10 = 256 := by decide

theorem upper_barrier {n d t : ℕ} (h : t ≤ n) {y : ℚ} (hy : y ≤ M n d) :
    (M n d : ℚ) + 2*t + y ≤ 2*M n d + 2*n := by
  have : (t : ℚ) ≤ n := by exact_mod_cast h
  linarith
end Ten
end Expansion



namespace Rank
open Module LinearMap Finset MvPolynomial
variable {K L : Type*} [Field K] [Field L] {n m : ℕ}

def tableValue (T : Table K n m) := (PermR90P5Border.eval T.w T.L).val

def columnTable (T : Table K n m) : Prop :=
  ∀ i j g, g.2 ≠ j → T.L i j g = 0

def exactLocus (K : Type*) [Field K] (n m : ℕ) (columns : Bool) : Set (Poly K n) :=
  {x | ∃ r ≤ m, ∃ T : Table K n r, (columns = true → columnTable T) ∧ tableValue T = x}

/-- Polynomial functions of linear coordinates on the ambient vector space. -/
inductive Test {K U : Type*} [Field K] [AddCommGroup U] [Module K U] : (U → K) → Prop
  | const (c : K) : Test (fun _ => c)
  | coord (L : U →ₗ[K] K) : Test (fun x => L x)
  | add {p q} : Test p → Test q → Test (fun x => p x + q x)
  | mul {p q} : Test p → Test q → Test (fun x => p x * q x)

section Closure
variable {U V W : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def zcl (K : Type*) [Field K] {U : Type*} [AddCommGroup U] [Module K U] (S : Set U) : Set U :=
  {x | ∀ p : U → K, Test p → (∀ y ∈ S, p y = 0) → p x = 0}

theorem subset_closed (S : Set U) : S ⊆ zcl K S := fun _ hx _ _ h => h _ hx

theorem closure_mono {S T : Set U} (h : S ⊆ T) : zcl K S ⊆ zcl K T :=
  fun _ hx p hp hv => hx p hp (fun y hy => hv y (h hy))

theorem test_linear (f : U →ₗ[K] V) {p : V → K} (h : Test p) : Test (fun x => p (f x)) := by
  induction h with
  | const c => exact Test.const c
  | coord l => exact Test.coord (l.comp f)
  | add _ _ ih jh => exact Test.add ih jh
  | mul _ _ ih jh => exact Test.mul ih jh

theorem closed_map (f : U →ₗ[K] V) {S : Set U} {T : Set V}
    (h : ∀ x ∈ S, f x ∈ zcl K T) {x : U} (hx : x ∈ zcl K S) : f x ∈ zcl K T := by
  intro p hp hv
  exact hx _ (test_linear f hp) (fun y hy => h y hy p hp hv)

theorem closed_bilinear (f : U →ₗ[K] V →ₗ[K] W) {S : Set U} {T : Set V} {R : Set W}
    (h : ∀ x ∈ S, ∀ y ∈ T, f x y ∈ R) {x : U} {y : V}
    (hx : x ∈ zcl K S) (hy : y ∈ zcl K T) : f x y ∈ zcl K R :=
  closed_map (f.flip y) (fun a ha =>
    closed_map (f a) (fun b hb => subset_closed R (h a ha b hb)) hy) hx
end Closure

def Ordinary (K : Type*) [Field K] (n m : ℕ) :=
  (target K n).val ∈ exactLocus K n m false

def Border (L : Type*) [Field L] (n m : ℕ) :=
  (target L n).val ∈ zcl L (exactLocus L n m false)

/-- Tensor locus in the column-multilinear embedding, with one slot per column. -/
def ColumnBorder (L : Type*) [Field L] (n m : ℕ) :=
  (target L n).val ∈ zcl L (exactLocus L n m true)

def AtRank (P : ℕ → Prop) (r : ℕ) := P r ∧ ∀ k, P k → r ≤ k

theorem locus_mono {r : ℕ} (h : r ≤ m) {b : Bool} :
    exactLocus K n r b ⊆ exactLocus K n m b := by
  rintro _ ⟨k,hk,t,hc,ht⟩
  exact ⟨k,hk.trans h,t,hc,ht⟩

theorem column_embedding : exactLocus K n m true ⊆ exactLocus K n m false := by
  rintro _ ⟨k,hk,t,_,ht⟩
  exact ⟨k,hk,t,by simp,ht⟩

theorem tensor_border (h : ColumnBorder L n m) : Border L n m :=
  closure_mono column_embedding h

theorem ordinary_border (h : Ordinary K n m) : Border K n m := subset_closed _ h

theorem border_mono {r : ℕ} (h : r ≤ m) (hr : Border L n r) : Border L n m :=
  closure_mono (locus_mono h) hr

def extendTable (φ : K →+* L) (T : Table K n m) : Table L n m :=
  ⟨fun i => φ (T.w i),fun i j g => φ (T.L i j g)⟩

theorem extend_value (φ : K →+* L) (T : Table K n m) :
    tableValue (extendTable φ T) = MvPolynomial.map φ (tableValue T) := by
  simp only [tableValue,PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,extendTable,smul_eq_C_mul,map_sum,map_mul,map_prod,map_X,map_C]

theorem extend_target (φ : K →+* L) (n : ℕ) :
    MvPolynomial.map φ (target K n).val = (target L n).val := by
  simp [target_apply,map_prod]

theorem scalar_extension (φ : K →+* L) (h : Ordinary K n m) : Ordinary L n m := by
  obtain ⟨r,hr,T,_,ht⟩ := h
  exact ⟨r,hr,extendTable φ T,by simp,by rw [extend_value,ht,extend_target]⟩

theorem ordinary_upper (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    Ordinary K n (G n) := by
  obtain ⟨T,ht⟩ := glynn_upper K n hn
  exact ⟨_,le_rfl,T,by simp,congrArg Subtype.val ht⟩

theorem column_upper (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    ColumnBorder K n (G n) := by
  apply subset_closed
  let e : Fin (G n) ≃ SigmaN n := (Fintype.equivFinOfCardEq (sigmaCard n (by omega))).symm
  let T : Table K n (G n) :=
    ⟨fun i => signWeight K (e i),fun i => signParent (e i) 1 false⟩
  refine ⟨_,le_rfl,T,?_,?_⟩
  · intro _ i j g hg
    simp [T,signParent,hg]
  simp only [tableValue,T,PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact (Equiv.sum_comp e (fun s => signWeight K s •
    (signTerm s (1 : Fin n → Kˣ) false).val)).trans (glynn_sum K n (by omega))

theorem border_upper (K : Type*) [Field K] [CharZero K] (hn : 2 ≤ n) :
    Border K n (G n) := ordinary_border (ordinary_upper K hn)

theorem p5_reduction [CharZero K] [CharZero L] [IsAlgClosed L] (φ : K →+* L)
    (arc : Border L 5 15 → Five.HasArc) :
    AtRank (Border L 5) 16 ∧ AtRank (Ordinary K 5) 16 ∧ AtRank (ColumnBorder L 5) 16 := by
  have lb (r) (h : Border L 5 r) : 16 ≤ r := by
    by_contra! hlt
    exact Five.no_arc (arc (border_mono (by omega) h))
  exact ⟨⟨border_upper L (by decide : 2 ≤ 5),lb⟩,
    ⟨ordinary_upper K (by decide : 2 ≤ 5),fun r h => lb r (ordinary_border (scalar_extension φ h))⟩,
    ⟨column_upper L (by decide : 2 ≤ 5),fun r h => lb r (tensor_border h)⟩⟩

theorem border_lower_reduction (hn : 5 ≤ n) (hb : Border L n m)
    (base : Border L n m → Expansion.C n (n/2) ≤ m)
    (arc : Border L n m → ∀ t, t ≤ n → Expansion.M n (n/2) + 2*t ≤ m →
      n*t < (n/2)^2 → Nonempty (Expansion.Cut n (n/2) m t 0)) :
    Expansion.closed n ≤ m := Expansion.lower_all hn (base hb) (arc hb)

theorem ten_reduction (hb : Border L 10 m)
    (arc : Border L 10 m → Nonempty (Expansion.Cut 10 5 m 4 56)) :
    260 ≤ m ∧ G 9 < m := by
  obtain ⟨h⟩ := arc hb
  exact ⟨Expansion.ten_lower h,Expansion.gap9 h⟩
end Rank


namespace Elementary
open Finset LinearMap Module
variable {n : ℕ} {K : Type*} [Field K]

abbrev Point (K : Type*) (n : ℕ) := Fin n → K
abbrev Form (K : Type*) [Field K] (n : ℕ) := Dual K (Point K n)

def elementary (x : Point K n) := ∑ j, ∏ i ∈ univ.erase j, x i

theorem one_zero {x : Point K n} {i : Fin n} (hi : x i = 0)
    (h : ∀ j, j ≠ i → x j ≠ 0) : elementary x ≠ 0 := by
  unfold elementary
  rw [sum_eq_single i]
  · exact prod_ne_zero_iff.mpr fun j hj => h j (mem_erase.mp hj).1
  · intro j _ hj
    exact prod_eq_zero (mem_erase.mpr ⟨hj.symm,mem_univ i⟩) hi
  · simp

theorem two_zero {x : Point K n} {i j : Fin n} (hne : i ≠ j)
    (hi : x i = 0) (hj : x j = 0) : elementary x = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases h : i = k
  · subst k; exact prod_eq_zero (mem_erase.mpr ⟨hne.symm,mem_univ j⟩) hj
  exact prod_eq_zero (mem_erase.mpr ⟨h,mem_univ i⟩) hi

theorem avoid [Infinite K] (U : Submodule K (Point K n)) (s : Finset (Fin n))
    (h : ∀ i ∈ s, ∃ x ∈ U, x i ≠ 0) : ∃ x ∈ U, ∀ i ∈ s, x i ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,U.zero_mem,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨x,hx,hxi⟩ := h i (mem_insert_self ..)
    obtain ⟨y,hy,hys⟩ := ih fun j hj => h _ (mem_insert_of_mem hj)
    obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset
      ((insert i s).image (fun j => -(y j) / x j))
    refine ⟨y+c • x,U.add_mem hy (U.smul_mem _ hx),?_⟩
    intro j hj he
    change y j + c*x j = 0 at he
    by_cases h0 : x j = 0
    · rw [h0,mul_zero,add_zero] at he
      rcases mem_insert.mp hj with rfl | hj'
      · exact hxi h0
      exact hys _ hj' he
    exact hc (mem_image.mpr ⟨j,hj,((eq_div_iff h0).mpr (by linear_combination he)).symm⟩)

def dead (U : Submodule K (Point K n)) (i : Fin n) := ∀ x ∈ U, x i = 0

theorem dependency [Infinite K] {U : Submodule K (Point K n)}
    (hz : ∀ x ∈ U, elementary x = 0) (i : Fin n) :
    ∃ j, j ≠ i ∧ ∀ x ∈ U, x i = 0 → x j = 0 := by
  by_contra! h
  let V := U ⊓ ker (Tangent.ev K i)
  have he : ∀ j ∈ univ.erase i, ∃ x ∈ V, x j ≠ 0 := by
    intro j hj
    obtain ⟨x,hx,hxi,hxj⟩ := h j (mem_erase.mp hj).1
    exact ⟨x,⟨hx,hxi⟩,hxj⟩
  obtain ⟨x,hx,hn⟩ := avoid V _ he
  exact one_zero (i := i) (x := x) hx.2
    (fun j hj => hn _ (mem_erase.mpr ⟨hj,mem_univ _⟩)) (hz x hx.1)

def unitAt (K : Type*) [Field K] (i : Fin n) : Point K n := fun j => if j = i then 1 else 0

theorem relation [Infinite K] {U : Submodule K (Point K n)}
    (hz : ∀ x ∈ U, elementary x = 0) (alive : ∀ i, ¬dead U i) (i : Fin n) :
    ∃ j, ∃ p ∈ U.dualAnnihilator, p (unitAt K i) ≠ 0 ∧
      ∀ k, k ≠ i → k ≠ j → p (unitAt K k) = 0 := by
  obtain ⟨j,hj,hij⟩ := dependency hz i
  have hy := alive j
  unfold dead at hy
  push Not at hy
  obtain ⟨y,hy,hjy⟩ := hy
  let p : Form K n := y j • Tangent.ev K i - y i • Tangent.ev K j
  have hp : p ∈ U.dualAnnihilator := by
    apply (U.mem_dualAnnihilator p).mpr
    intro x hx
    have h := hij (y i • x - x i • y) (U.sub_mem (U.smul_mem _ hx) (U.smul_mem _ hy))
      (by simp [mul_comm])
    change y i * x j - x i * y j = 0 at h
    change y j * x i - y i * x j = 0
    linear_combination -h
  exact ⟨j,p,hp,by simp [p,Tangent.ev,unitAt,hj,hjy],fun k h₁ h₂ => by
    simp [p,Tangent.ev,unitAt,h₁.symm,h₂.symm]⟩

theorem outside {s : Finset (Fin n)} (h : s.card < n) : ∃ i, i ∉ s := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card (s := s) (t := univ) (by simpa using h)
  exact ⟨i,hi⟩

theorem fresh4 (hn : 5 ≤ n) (a b c d : Fin n) : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  have h : ({a,b,c,d} : Finset (Fin n)).card < n := by
    have := card_insert_le a {b,c,d}
    have := card_insert_le b {c,d}
    have := card_insert_le c {d}
    have := card_singleton d
    omega
  simpa using outside h

theorem two_span {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (A : Submodule K V) (hd : finrank K A ≤ 2) (p q : V) (hp : p ∈ A) (hq : q ∈ A)
    (hn : p ≠ 0) (line : q ∉ Submodule.span K {p}) :
    A = Submodule.span K {p,q} := by
  let S := Submodule.span K ({p,q} : Set V)
  have hs : S ≤ A := Submodule.span_le.mpr (by
    rintro x (rfl|h); exact hp
    rw [Set.mem_singleton_iff.mp h]; exact hq)
  have hl : Submodule.span K {p} ≤ S :=
    Submodule.span_mono (by simp)
  have hb : 1 < finrank K S := by
    by_contra! h
    have he := Submodule.eq_of_le_of_finrank_le hl (by rw [finrank_span_singleton hn]; exact h)
    exact line (he.symm ▸ (show q ∈ S from Submodule.subset_span (by simp)))
  exact (Submodule.eq_of_le_of_finrank_le hs (by omega)).symm

theorem coordinate_pair [Infinite K] (hn : 5 ≤ n) (U : Submodule K (Point K n))
    (hd : finrank K U.dualAnnihilator ≤ 2) (hz : ∀ x ∈ U, elementary x = 0) :
    ∃ i j : Fin n, i ≠ j ∧ dead U i ∧ dead U j := by
  by_cases h : ∃ i, dead U i
  · obtain ⟨i,hi⟩ := h
    obtain ⟨j,hj,he⟩ := dependency hz i
    exact ⟨i,j,hj.symm,hi,fun x hx => he _ hx (hi _ hx)⟩
  push Not at h
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨j,p,hp,pn,pz⟩ := relation hz h i
  obtain ⟨k,hki,hkj,_⟩ := fresh4 hn i j i j
  obtain ⟨l,q,hq,qn,qz⟩ := relation hz h k
  have sep : q ∉ Submodule.span K {p} := by
    intro he
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp he
    exact qn (by simp [pz k hki hkj])
  have he := two_span U.dualAnnihilator hd p q hp hq
    (fun he => pn (by rw [he];rfl)) sep
  obtain ⟨r,ri,rj,rk,rl⟩ := fresh4 hn i j k l
  obtain ⟨_,w,hw,wn,_⟩ := relation hz h r
  rw [he,Submodule.mem_span_pair] at hw
  obtain ⟨a,b,rfl⟩ := hw
  exact False.elim (wn (by simp [pz r ri rj,qz r rk rl]))


def pairMap (K : Type*) [Field K] (i j : Fin n) : Point K n →ₗ[K] K × K :=
  (Tangent.ev K i).prod (Tangent.ev K j)

theorem pair_surj (K : Type*) [Field K] {i j : Fin n} (hne : i ≠ j) :
    Function.Surjective (pairMap K i j) := by
  rintro ⟨a,b⟩
  exact ⟨fun k => if k = i then a else b,Prod.ext (by simp [pairMap,Tangent.ev]) (by simp [pairMap,Tangent.ev,hne.symm])⟩

theorem pair_classification [Infinite K] (hn : 5 ≤ n) (f g : Form K n)
    (hz : ∀ x, f x = 0 → g x = 0 → elementary x = 0) :
    ∃ i j : Fin n, i ≠ j ∧ Function.Surjective (f.prod g) ∧
    ∀ x, (f x = 0 ∧ g x = 0) ↔ (x i = 0 ∧ x j = 0) := by
  let U := ker (f.prod g)
  have hr := (f.prod g).finrank_range_add_finrank_ker
  have hc : finrank K (K × K) = 2 := by simp [finrank_prod]
  have hl := Submodule.finrank_le (range (f.prod g))
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have hd : finrank K U.dualAnnihilator ≤ 2 := by unfold U at *; omega
  obtain ⟨i,j,he,hi,hj⟩ := coordinate_pair hn U hd (by
    intro x hx
    have ht := mem_ker.mp hx
    exact hz x (congrArg Prod.fst ht) (congrArg Prod.snd ht))
  have hsub : U ≤ ker (pairMap K i j) := fun x hx => Prod.ext (hi x hx) (hj x hx)
  have heq := (pairMap K i j).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr (pair_surj K he),finrank_top,hc] at heq
  have eq := Submodule.eq_of_le_of_finrank_le hsub (by omega)
  refine ⟨i,j,he,?_,?_⟩
  · apply range_eq_top.mp
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [finrank_top]
    change finrank K (range (f.prod g)) + finrank K U = _ at hr
    rw [eq] at hr
    omega
  · intro x
    have hx : x ∈ U ↔ x ∈ ker (pairMap K i j) := by rw [eq]
    simp [U,mem_ker,pairMap,Tangent.ev] at hx
    exact hx

theorem pair_read (f g : Form K n) {i j : Fin n}
    (h : ∀ x, (f x = 0 ∧ g x = 0) ↔ (x i = 0 ∧ x j = 0))
    {x y : Point K n} (hi : x i = y i) (hj : x j = y j) :
    f x = f y ∧ g x = g y := by
  have he := (h (x-y)).mpr ⟨sub_eq_zero.mpr hi,sub_eq_zero.mpr hj⟩
  simpa [sub_eq_zero] using he

theorem both_active (f g : Form K n) {i j : Fin n} (he : i ≠ j)
    (sur : Function.Surjective (f.prod g))
    (h : ∀ x, (f x = 0 ∧ g x = 0) ↔ (x i = 0 ∧ x j = 0))
    (x : Point K n) (hx : f x = 0) (hn : ∀ k, x k ≠ 0) :
    f (unitAt K i) ≠ 0 := by
  intro hf
  obtain ⟨y,hy⟩ := sur (1,0)
  let b := y j / x j
  let a := y i - b*x i
  have eq : f y = f (a • unitAt K i + b • x) :=
    (pair_read f g h (by simp [unitAt,a]) (by simp [unitAt,he.symm,b,div_mul_cancel₀ _ (hn j)])).1
  have hu : f y = 1 := congrArg Prod.fst hy
  simp [hu,hf,hx] at eq

def product {ι : Type*} [Fintype ι] (f : ι → Form K n) (x : Point K n) := ∏ i, f i x

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem product_zero {f : ι → Form K n} {x : Point K n} {i : ι} (h : f i x = 0) :
    product f x = 0 := prod_eq_zero (mem_univ i) h

theorem pair_vanish {f : ι → Form K n} {g : κ → Form K n}
    (rep : ∀ x, elementary x = product f x + product g x) (a : ι) (b : κ) :
    ∀ x, f a x = 0 → g b x = 0 → elementary x = 0 := by
  intro x hf hg
  rw [rep,product_zero hf,product_zero hg,add_zero]

theorem zero_on_torus [Infinite K] [Nonempty κ] (hn : 5 ≤ n)
    {f : ι → Form K n} {g : κ → Form K n}
    (rep : ∀ x, elementary x = product f x + product g x) (a : ι)
    (x : Point K n) (hx : f a x = 0) (ht : ∀ k, x k ≠ 0) : False := by
  obtain ⟨b⟩ : Nonempty κ := inferInstance
  obtain ⟨i,j,hij,sur,h⟩ := pair_classification hn _ _ (pair_vanish rep a b)
  have ai := both_active _ _ hij sur h x hx ht
  have aj := both_active _ _ hij.symm sur (fun z => (h z).trans and_comm) x hx ht
  have const (y : Point K n) (hi : y i = x i) (hj : y j = x j) :
      elementary y = product g x := by
    have hy := (pair_read _ _ h hi hj).1.trans hx
    rw [rep,product_zero hy,zero_add]
    apply prod_congr rfl
    intro c _
    obtain ⟨p,q,hpq,_,hw⟩ := pair_classification hn _ _ (pair_vanish rep a c)
    have cover (k : Fin n) (hk : f a (unitAt K k) ≠ 0) : k = p ∨ k = q := by
      by_contra! hh
      exact hk ((hw _).mpr ⟨by simp [unitAt,hh.1.symm],by simp [unitAt,hh.2.symm]⟩).1
    have := cover i ai
    have := cover j aj
    have hp : p = i ∨ p = j := by grind
    have hq : q = i ∨ q = j := by grind
    exact (pair_read _ _ hw (by rcases hp with rfl|rfl <;> assumption)
      (by rcases hq with rfl|rfl <;> assumption)).2
  obtain ⟨k,ki,kj,_⟩ := fresh4 hn i j i j
  obtain ⟨l,li,lj,lk,_⟩ := fresh4 hn i j k k
  let y : Point K n := fun r => if r = k then 0 else x r
  let z : Point K n := fun r => if r = l then 0 else y r
  have cy := const y (by simp [y,ki.symm]) (by simp [y,kj.symm])
  have cz := const z (by simp [z,y,li.symm,ki.symm]) (by simp [z,y,lj.symm,kj.symm])
  have hy : elementary y ≠ 0 := one_zero (i := k) (by simp [y])
    (fun r hr => by simp [y,hr,ht])
  have hz : elementary z = 0 := two_zero lk (by simp [z]) (by simp [z,y,lk.symm])
  exact hy (cy.trans (cz.symm.trans hz))

theorem coordinate_only [Infinite K] [Nonempty κ] (hn : 5 ≤ n)
    {f : ι → Form K n} {g : κ → Form K n}
    (rep : ∀ x, elementary x = product f x + product g x) (a : ι) :
    ∃ i, ∀ x, f a x = 0 ↔ x i = 0 := by
  have he : ∃ i, dead (ker (f a)) i := by
    by_contra! h
    have alive (i : Fin n) (_ : i ∈ univ) : ∃ x ∈ ker (f a), x i ≠ 0 := by
      have := h i
      unfold dead at this
      push Not at this
      exact this
    obtain ⟨x,hx,hz⟩ := avoid _ _ alive
    exact zero_on_torus hn rep a x hx (fun k => hz k (mem_univ _))
  obtain ⟨i,hi⟩ := he
  have hl : ker (f a) ≤ ker (Tangent.ev K i) := fun x hx => hi x hx
  have eq := Submodule.eq_of_le_of_finrank_le hl (by
    have hd := (f a).finrank_range_add_finrank_ker
    have hu := (range (f a)).finrank_le
    rw [finrank_self] at hu
    change _ = finrank K (Fin n → K) at hd
    rw [finrank_pi,Fintype.card_fin] at hd
    rw [Tangent.ev_dim]; omega)
  refine ⟨i,fun x => ?_⟩
  change x ∈ ker (f a) ↔ x ∈ ker (Tangent.ev K i)
  rw [eq]


def omitPoint (K : Type*) [Field K] (i : Fin n) : Point K n := fun k => if k = i then 0 else 1

theorem omit_nonzero (K : Type*) [Field K] (i : Fin n) :
    elementary (omitPoint K i) ≠ 0 :=
  one_zero (i := i) (by simp [omitPoint]) (fun j hj => by simp [omitPoint,hj])

theorem all_others [Infinite K] [Nonempty ι] (hn : 5 ≤ n)
    {f : ι → Form K n} {g : κ → Form K n}
    (rep : ∀ x, elementary x = product f x + product g x) {a : ι} {i k : Fin n}
    (ha : ∀ x, f a x = 0 ↔ x i = 0) (hk : k ≠ i) :
    product g (omitPoint K k) = 0 := by
  have hi : product g (omitPoint K i) ≠ 0 := by
    intro h
    apply omit_nonzero K i
    rw [rep,h,product_zero ((ha _).mpr (by simp [omitPoint])),add_zero]
  let z : Point K n := fun l => if l = i ∨ l = k then 0 else 1
  have hz := two_zero (x := z) hk (by simp [z]) (by simp [z])
  rw [rep,product_zero ((ha _).mpr (by simp [z])),zero_add] at hz
  obtain ⟨b,_,hb⟩ := prod_eq_zero_iff.mp hz
  obtain ⟨j,hj⟩ := coordinate_only (f := g) (g := f) hn
    (fun x => (rep x).trans (add_comm _ _)) b
  have he := (hj _).mp hb
  by_cases hji : j = i
  · exact False.elim (hi (product_zero ((hj _).mpr (by simp [omitPoint,hji]))))
  have hjk : j = k := by by_contra h; simp [z,hji,h] at he
  exact product_zero ((hj _).mpr (by simp [omitPoint,hjk]))

theorem no_two_products [Infinite K] [Nonempty ι] [Nonempty κ] (hn : 5 ≤ n)
    (f : ι → Form K n) (g : κ → Form K n)
    (rep : ∀ x, elementary x = product f x + product g x) : False := by
  obtain ⟨a⟩ : Nonempty ι := inferInstance
  obtain ⟨b⟩ : Nonempty κ := inferInstance
  have swap : ∀ x, elementary x = product g x + product f x :=
    fun x => (rep x).trans (add_comm _ _)
  obtain ⟨i,hi⟩ := coordinate_only hn rep a
  obtain ⟨j,hj⟩ := coordinate_only hn swap b
  obtain ⟨k,ki,kj,_⟩ := fresh4 hn i j i j
  apply omit_nonzero K k
  rw [rep,all_others hn rep hi ki,all_others hn swap hj kj,add_zero]

def formPoly (f : Form K n) : MvPolynomial (Fin n) K :=
  ∑ i, f (unitAt K i) • MvPolynomial.X i

def elemPoly (K : Type*) [Field K] (n : ℕ) : MvPolynomial (Fin n) K :=
  ∑ j, ∏ i ∈ univ.erase j, MvPolynomial.X i

theorem eval_form (f : Form K n) (x : Point K n) :
    MvPolynomial.eval x (formPoly f) = f x := by
  have he : (∑ i, x i • unitAt K i) = x := by
    funext j
    simp [Finset.sum_apply,unitAt]
  have he' := congrArg f he
  rw [map_sum] at he'
  simp only [map_smul,smul_eq_mul] at he'
  simp [formPoly,MvPolynomial.smul_eq_C_mul,mul_comm,he']

theorem eval_elem (x : Point K n) : MvPolynomial.eval x (elemPoly K n) = elementary x := by
  simp [elemPoly,elementary,map_prod]

theorem elementary_rank [CharZero K] (hn : 5 ≤ n) {m : ℕ}
    (F : Fin m → Fin (n-1) → Form K n)
    (he : elemPoly K n = ∑ a, ∏ i, formPoly (F a i)) : 3 ≤ m := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have : Nonempty (Fin (n-1)) := ⟨⟨0,by omega⟩⟩
  have h (x : Point K n) : elementary x = ∑ a, product (F a) x := by
    rw [← eval_elem,he,map_sum]
    simp [product,map_prod,eval_form]
  by_contra! hm
  interval_cases m
  · let i : Fin n := ⟨0,by omega⟩
    exact omit_nonzero K i (by simpa using h (omitPoint K i))
  · apply no_two_products hn (F 0) (fun _ : Fin 1 => 0)
    intro x
    simpa [product] using h x
  · apply no_two_products hn (F 0) (F 1)
    intro x
    simpa [Fin.sum_univ_two] using h x

end Elementary


namespace Partial
open Finset
open scoped Classical
variable {K : Type*} [Field K] {n r d : ℕ}

def sign (K : Type*) [Field K] (u : Fin r → Bool) (i : Fin r) : K :=
  if u i then -1 else 1

def factor (K : Type*) [Field K] (w : Fin d → Fin r) (u : Fin r → Bool) :=
  (∏ i, sign K u i) * ∏ j, sign K u (w j)

def Good (K : Type*) [Field K] (w : Fin d → Fin r) := ∀ u, factor K w u = 1

def visible (r d : ℕ) := ∃ k, d = r + 2*k

theorem factor_mul (K : Type*) [Field K] (w : Fin d → Fin r) (u v : Fin r → Bool) :
    factor K w (fun i => xor (u i) (v i)) = factor K w u * factor K w v := by
  have h (i) : sign K (fun j => xor (u j) (v j)) i = sign K u i * sign K v i := by
    cases hu : u i <;> cases hv : v i <;> simp [sign,hu,hv]
  simp only [factor,h,prod_mul_distrib]
  ring

theorem signed_filter (K : Type*) [Field K] [CharZero K] (w : Fin d → Fin r) :
    (∑ u, factor K w u) = if Good K w then (2:K)^r else 0 := by
  by_cases h : Good K w
  · simp [h, show ∀ u, factor K w u = 1 from h]
  rw [ite_eq_right h]
  unfold Good at h
  push Not at h
  obtain ⟨u,hu⟩ := h
  let f := fun v : Fin r → Bool => fun i => xor (u i) (v i)
  have hf : Function.Involutive f := by
    intro v
    funext i
    simp [f]
  have eq : ∑ v, factor K w (f v) = ∑ v, factor K w v :=
    Equiv.sum_comp hf.toPerm (factor K w)
  simp only [f,factor_mul,← mul_sum] at eq
  exact (mul_eq_zero.mp (show (factor K w u-1) * ∑ v, factor K w v = 0 by
    rw [sub_mul,eq,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu)

theorem good_surjective [CharZero K] {w : Fin d → Fin r} (h : Good K w) :
    Function.Surjective w := by
  by_contra hn
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  have he := h (fun j => decide (j = i))
  simp [factor,sign,hi] at he
  exact (by norm_num : (-1:K) ≠ 1) he

theorem good_visible [CharZero K] {w : Fin d → Fin r} (h : Good K w) : visible r d := by
  have hl := Fintype.card_le_of_surjective w (good_surjective h)
  simp only [Fintype.card_fin] at hl
  have he := h (fun _ => true)
  simp only [factor,sign,↓reduceIte,prod_const,card_univ,Fintype.card_fin,← pow_add] at he
  have hv : Even (r+d) := by
    by_contra hn
    have hf := (Nat.not_even_iff_odd.mp hn).neg_one_pow (α := K)
    rw [he] at hf
    norm_num at hf
  obtain ⟨k,hk⟩ := hv
  exact ⟨k-r,by omega⟩

theorem good_exists (K : Type*) [Field K] (hr : 0 < r) (hv : visible r d) :
    ∃ w : Fin d → Fin r, Good K w := by
  obtain ⟨k,rfl⟩ := hv
  let o : Fin r := ⟨0,hr⟩
  let w := Fin.append (fun i : Fin r => i) (fun _ : Fin (2*k) => o)
  refine ⟨w,fun u => ?_⟩
  have hs (i) : sign K u i ^ 2 = 1 := by unfold sign; split <;> simp
  rw [factor,Fin.prod_univ_add]
  simp only [w,Fin.append_left,Fin.append_right,prod_const,card_univ,Fintype.card_fin,
    pow_mul,hs,one_pow,mul_one,← sq,← prod_pow]

def countGood (K : Type*) [Field K] (r d : ℕ) :=
  (univ.filter (fun w : Fin d → Fin r => Good K w)).card

theorem countGood_pos (K : Type*) [Field K] (hr : 0 < r) (hv : visible r d) :
    0 < countGood K r d := by
  obtain ⟨w,h⟩ := good_exists K hr hv
  exact card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,h⟩⟩

def Block (d : ℕ) (H : (Fin n → K) → K) :=
  ∃ (m : ℕ) (c : Fin m → K) (w : Fin m → Fin d → Fin n),
    ∀ a, H a = ∑ i, c i * ∏ j, a (w i j)

def project (r : ℕ) (H : (Fin n → K) → K) (Y : Fin r → Fin n → K) : K :=
  (∑ u : Fin r → Bool, (∏ i, sign K u i) * H (fun j => ∑ i, sign K u i * Y i j)) / 2^r

theorem project_word [CharZero K] (w : Fin d → Fin n) (Y : Fin r → Fin n → K) :
    project r (fun a => ∏ j, a (w j)) Y =
      ∑ t : Fin d → Fin r with Good K t, ∏ j, Y (t j) (w j) := by
  unfold project
  simp_rw [Fintype.prod_sum,mul_sum]
  rw [sum_comm,div_eq_mul_inv,sum_mul,sum_filter]
  apply sum_congr rfl
  intro t _
  have he (u : Fin r → Bool) :
      (∏ i, sign K u i) * (∏ j, sign K u (t j) * Y (t j) (w j)) =
      factor K t u * ∏ j, Y (t j) (w j) := by rw [prod_mul_distrib,factor,mul_assoc]
  simp_rw [he,← sum_mul,signed_filter]
  split
  · field_simp
  · simp

theorem project_expand [CharZero K] {H : (Fin n → K) → K} {m : ℕ}
    (c : Fin m → K) (w : Fin m → Fin d → Fin n)
    (h : ∀ a, H a = ∑ i, c i * ∏ j, a (w i j)) (Y : Fin r → Fin n → K) :
    project r H Y = ∑ i, c i * ∑ t : Fin d → Fin r with Good K t, ∏ j, Y (t j) (w i j) := by
  simp_rw [← project_word]
  unfold project
  simp_rw [h,mul_sum]
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  simp_rw [div_eq_mul_inv,← mul_assoc,mul_sum]
  exact congrArg (· * ((2:K)^r)⁻¹) (sum_congr rfl (fun u _ => by ring))

theorem diagonal [CharZero K] {H : (Fin n → K) → K} (h : Block d H) (a : Fin n → K) :
    project r H (fun _ => a) = (countGood K r d : K) * H a := by
  obtain ⟨m,c,w,h⟩ := h
  rw [project_expand c w h,h,mul_sum]
  exact sum_congr rfl fun i _ => by rw [sum_const,nsmul_eq_mul,countGood]; ring

theorem invisible [CharZero K] {H : (Fin n → K) → K} (h : Block d H)
    (hv : ¬ visible r d) : project r H = 0 := by
  obtain ⟨m,c,w,h⟩ := h
  funext Y
  rw [project_expand c w h]
  have he : univ.filter (fun w : Fin d → Fin r => Good K w) = ∅ := by
    ext w
    exact iff_of_false (fun hw => hv (good_visible (mem_filter.mp hw).2)) (by simp)
  simp [he]

theorem left_inverse [CharZero K] (hr : 0 < r) (hv : visible r d)
    {H : (Fin n → K) → K} (h : Block d H) (a : Fin n → K) :
    project r H (fun _ => a) / (countGood K r d : K) = H a := by
  rw [diagonal h,mul_div_cancel_left₀ _ (by exact_mod_cast (countGood_pos K hr hv).ne')]

theorem completion_iff [CharZero K] (hr : 0 < r) (H T : ℕ → (Fin n → K) → K)
    (hH : ∀ d, Block d (H d)) (hT : ∀ d, Block d (T d)) :
    (∀ d, project r (H d) = project r (T d)) ↔ ∀ d, visible r d → H d = T d := by
  constructor
  · intro he d hv
    funext a
    rw [← left_inverse hr hv (hH d) a,he d,left_inverse hr hv (hT d)]
  · intro he d
    by_cases hv : visible r d
    · rw [he d hv]
    rw [invisible (hH d) hv,invisible (hT d) hv]

end Partial


namespace Lift
open Finset MvPolynomial Rank
variable {K : Type*} [Field K] {n k r m a b : ℕ}

abbrev Block (k r : ℕ) := Expansion.Level (k+r) k

def front (s : Block k r) := (s.val.orderIsoOfFin s.property).toEquiv

def back (s : Block k r) : Fin r ≃ {x : Fin (k+r) // x ∉ s.val} :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,s.property,Fintype.card_fin]; omega)).symm

abbrev Data (k r : ℕ) := Block k r × Equiv.Perm (Fin k) × Equiv.Perm (Fin r)

def shuffle (x : Data k r) : Equiv.Perm (Fin (k+r)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (x.2.1.trans (front x.1))
    (x.2.2.trans (back x.1)))).trans (Equiv.sumCompl (· ∈ x.1.val))

theorem shuffle_left (x : Data k r) (i : Fin k) :
    shuffle x (Fin.castAdd r i) = (front x.1 (x.2.1 i)).val := by simp [shuffle]

theorem shuffle_right (x : Data k r) (i : Fin r) :
    shuffle x (Fin.natAdd k i) = (back x.1 (x.2.2 i)).val := by simp [shuffle]

theorem shuffle_inj (k r : ℕ) : Function.Injective (shuffle (k := k) (r := r)) := by
  rintro ⟨s,u,v⟩ ⟨t,w,z⟩ h
  have hf (i) : (front s (u i)).val = (front t (w i)).val := by
    simpa only [shuffle_left] using DFunLike.congr_fun h (Fin.castAdd r i)
  have hb (i) : (back s (v i)).val = (back t (z i)).val := by
    simpa only [shuffle_right] using DFunLike.congr_fun h (Fin.natAdd k i)
  have he : s = t := by
    apply Subtype.ext
    apply eq_of_subset_of_card_le _ (t.property.trans s.property.symm).le
    intro y hy
    obtain ⟨i,hi⟩ := (u.trans (front s)).surjective ⟨y,hy⟩
    have hi' : (front s (u i)).val = y := congrArg Subtype.val hi
    rw [← hi',hf]
    exact (front t (w i)).property
  subst t
  have hu : u = w := Equiv.ext fun i => (front s).injective (Subtype.ext (hf i))
  have hv : v = z := Equiv.ext fun i => (back s).injective (Subtype.ext (hb i))
  rw [hu,hv]

theorem shuffle_bij (k r : ℕ) : Function.Bijective (shuffle (k := k) (r := r)) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨shuffle_inj k r,?_⟩
  simp only [Data,Block,Fintype.card_prod,Expansion.level_size,Fintype.card_perm,Fintype.card_fin]
  rw [← mul_assoc]
  simpa using Nat.choose_mul_factorial_mul_factorial (show k ≤ k+r by omega)

def left (s : Block k r) (g : Cell k) : Cell (k+r) :=
  (Fin.castAdd r g.1,(front s g.2).val)

def right (s : Block k r) (g : Cell r) : Cell (k+r) :=
  (Fin.natAdd k g.1,(back s g.2).val)

def laplace (K : Type*) [Field K] (k r : ℕ) :
    Poly K k →ₗ[K] Poly K r →ₗ[K] Poly K (k+r) :=
  LinearMap.mk₂ K (fun p q => ∑ s : Block k r, rename (left s) p * rename (right s) q)
    (by intros; simp [add_mul,sum_add_distrib])
    (by intros; simp [Finset.smul_sum])
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [Finset.smul_sum])

theorem laplace_target (K : Type*) [Field K] (k r : ℕ) :
    laplace K k r (target K k).val (target K r).val = (target K (k+r)).val := by
  let e := Equiv.ofBijective _ (shuffle_bij k r)
  rw [target_apply K (k+r),← Equiv.sum_comp e
    (fun σ : Equiv.Perm (Fin (k+r)) => ∏ i, X (i,σ i) : _ → Poly K (k+r))]
  change (∑ s : Block k r, rename (left s) (target K k).val * rename (right s) (target K r).val) =
    ∑ x : Data k r, ∏ i, X (i,shuffle x i)
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,target_apply,target_apply,map_sum,map_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [Fin.prod_univ_add]
  simp only [map_prod,rename_X,shuffle_left,shuffle_right,left,right]

def push (e : Cell k → Cell n) (v : Cell k → K) : Cell n → K :=
  fun y => ∑ g, if e g = y then v g else 0

theorem push_form (e : Cell k → Cell n) (v : Cell k → K) :
    (linear K n (push e v)).val = rename e (linear K k v).val := by
  rw [linear_apply,linear_apply,map_sum]
  simp only [push,sum_smul]
  rw [sum_comm]
  simp [ite_smul]

def merge (s : Block k r) (p : Parent K k) (q : Parent K r) : Parent K (k+r) :=
  Fin.append (fun j => push (left s) (p j)) (fun j => push (right s) (q j))

theorem merge_term (s : Block k r) (p : Parent K k) (q : Parent K r) :
    (term (merge s p q)).val = rename (left s) (term p).val * rename (right s) (term q).val := by
  rw [term_apply,Fin.prod_univ_add]
  simp only [merge,Fin.append_left,Fin.append_right,push_form,term_apply,map_prod]

theorem realize {ι : Type*} [Fintype ι] (w : ι → K) (L : ι → Parent K n)
    (hc : Fintype.card ι ≤ m) :
    (∑ i, w i • (term (L i)).val) ∈ exactLocus K n m false := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,hc,⟨w ∘ e,L ∘ e⟩,by simp,?_⟩
  simp only [tableValue,PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower]
  exact Equiv.sum_comp e (fun i => w i • (term (L i)).val)

theorem laplace_locus {p : Poly K k} {q : Poly K r} (hp : p ∈ exactLocus K k a false)
    (hq : q ∈ exactLocus K r b false) :
    laplace K k r p q ∈ exactLocus K (k+r) ((k+r).choose k * a * b) false := by
  obtain ⟨u,hu,P,_,rfl⟩ := hp
  obtain ⟨v,hv,Q,_,rfl⟩ := hq
  let w := fun x : Block k r × Fin u × Fin v => P.w x.2.1 * Q.w x.2.2
  let L := fun x : Block k r × Fin u × Fin v => merge x.1 (P.L x.2.1) (Q.L x.2.2)
  have hcard : Fintype.card (Block k r × Fin u × Fin v) ≤ (k+r).choose k * a * b := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      Expansion.level_size,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hu hv)
  have he := realize w L hcard
  change (∑ s : Block k r, rename (left s) (tableValue P) * rename (right s) (tableValue Q)) ∈ _
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_prod_type,L,w,merge_term] at he
  simp only [tableValue,PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    map_sum,map_smul,sum_mul]
  simpa only [mul_sum,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm (Q.w _) (P.w _)] using he

theorem ordinary_up (ha : Ordinary K k a) (hb : Ordinary K r b) :
    Ordinary K (k+r) ((k+r).choose k*a*b) := by
  unfold Ordinary
  rw [← laplace_target]
  exact laplace_locus ha hb

theorem border_up (ha : Border K k a) (hb : Border K r b) :
    Border K (k+r) ((k+r).choose k*a*b) := by
  unfold Border
  rw [← laplace_target]
  exact closed_bilinear _ (fun _ hp _ hq => laplace_locus hp hq) ha hb

theorem ordinary_min [CharZero K] (hn : 2 ≤ k+r) (ha : Ordinary K k a)
    (hb : Ordinary K r b) (h : AtRank (Ordinary K (k+r)) m) :
    m ≤ min (G (k+r)) ((k+r).choose k*a*b) :=
  le_min (h.2 _ (ordinary_upper K hn)) (h.2 _ (ordinary_up ha hb))

theorem border_min [CharZero K] (hn : 2 ≤ k+r) (ha : Border K k a)
    (hb : Border K r b) (h : AtRank (Border K (k+r)) m) :
    m ≤ min (G (k+r)) ((k+r).choose k*a*b) :=
  le_min (h.2 _ (border_upper K hn)) (h.2 _ (border_up ha hb))


def embedPerm (r : ℕ) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k+r)) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr σ (Equiv.refl (Fin r)))).trans finSumFinEquiv

theorem embed_left (r : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    embedPerm r σ (Fin.castAdd r i) = Fin.castAdd r (σ i) := by simp [embedPerm]

theorem embed_right (σ : Equiv.Perm (Fin k)) (i : Fin r) :
    embedPerm r σ (Fin.natAdd k i) = Fin.natAdd k i := by simp [embedPerm]

theorem embed_inj (k r : ℕ) : Function.Injective (embedPerm (k := k) r) := by
  intro σ τ he
  apply Equiv.ext
  intro i
  apply Fin.castAdd_injective k r
  rw [← embed_left,← embed_left,he]

theorem embed_range (σ : Equiv.Perm (Fin (k+r)))
    (h : ∀ i : Fin r, σ (Fin.natAdd k i) = Fin.natAdd k i) : σ ∈ Set.range (embedPerm r) := by
  have hl (i : Fin k) : ∃ j : Fin k, σ (Fin.castAdd r i) = Fin.castAdd r j := by
    generalize he : σ (Fin.castAdd r i) = y
    induction y using Fin.addCases with
    | left j => exact ⟨j,rfl⟩
    | right j =>
      have hx := σ.injective (he.trans (h j).symm)
      have := congrArg Fin.val hx
      simp at this
      omega
  choose f hf using hl
  have hi : Function.Injective f := by
    intro i j he
    exact Fin.castAdd_injective k r (σ.injective (by rw [hf,hf,he]))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩)
  refine ⟨e,Equiv.ext fun i => ?_⟩
  induction i using Fin.addCases with
  | left j => rw [embed_left]; exact (hf j).symm
  | right j => rw [embed_right,h]

def blockCell (K : Type*) [Field K] (k r : ℕ) (g : Cell (k+r)) : Polynomial (Poly K k) :=
  Fin.addCases (m := k) (n := r)
    (fun i => Fin.addCases (m := k) (n := r) (fun j => Polynomial.C (X (i,j))) (fun _ => 0) g.2)
    (fun _ => if g.1 = g.2 then Polynomial.X else 0) g.1

def blockMap (K : Type*) [Field K] (k r : ℕ) : Poly K (k+r) →ₐ[K] Polynomial (Poly K k) :=
  MvPolynomial.aeval (blockCell K k r)

theorem block_target (K : Type*) [Field K] (k r : ℕ) :
    blockMap K k r (target K (k+r)).val =
      Polynomial.C (target K k).val * Polynomial.X^r := by
  rw [blockMap,target_apply,target_apply,map_sum,map_sum,sum_mul]
  symm
  apply Fintype.sum_of_injective _ (embed_inj k r)
  · intro σ hσ
    have hn : ¬∀ i : Fin r, σ (Fin.natAdd k i) = Fin.natAdd k i :=
      fun h => hσ (embed_range σ h)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [map_prod]
    apply prod_eq_zero (mem_univ (Fin.natAdd k i))
    simp [blockCell,hi.symm]
  · intro σ
    rw [map_prod,map_prod,Fin.prod_univ_add]
    simp [blockCell,embed_left,embed_right]

def remove (K : Type*) [Field K] (k r : ℕ) : Poly K (k+r) →ₗ[K] Poly K k where
  toFun p := (blockMap K k r p).coeff r
  map_add' p q := by rw [map_add,Polynomial.coeff_add]
  map_smul' c p := by rw [map_smul,AddMonoidAlgebra.coeff_smul_apply]; rfl

theorem remove_target (K : Type*) [Field K] (k r : ℕ) :
    remove K k r (target K (k+r)).val = (target K k).val := by
  change (blockMap K k r _).coeff r = _
  rw [block_target,Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]

def projected (k r : ℕ) (v : Cell (k+r) → K) : Cell k → K :=
  fun g => v (Fin.castAdd r g.1,Fin.castAdd r g.2)

def tail (k r : ℕ) (v : Cell (k+r) → K) := ∑ i : Fin r, v (Fin.natAdd k i,Fin.natAdd k i)

theorem block_linear (k r : ℕ) (v : Cell (k+r) → K) :
    blockMap K k r (linear K (k+r) v).val =
    Polynomial.C (linear K k (projected k r v)).val + tail k r v • Polynomial.X := by
  rw [blockMap,linear_apply,linear_apply,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fin.sum_univ_add,map_add,map_sum,map_sum,map_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_add]
    simp [blockCell,projected]
  · unfold tail
    rw [sum_smul]
    apply sum_congr rfl
    intro i _
    simp [blockCell]

theorem coeff_expansion (L : Fin n → Poly K k) (b : Fin n → K) (r : ℕ) :
    (∏ j, (b j • (Polynomial.X : Polynomial (Poly K k)) + Polynomial.C (L j))).coeff r =
      ∑ S : Expansion.Level n r, (∏ j ∈ S.val, b j) • ∏ j ∈ S.valᶜ, L j := by
  rw [prod_add]
  have h (S : Finset (Fin n)) :
      ((∏ j ∈ S, b j • (Polynomial.X : Polynomial (Poly K k))) *
      ∏ j ∈ univ \ S, Polynomial.C (L j)).coeff r =
      if S.card = r then (∏ j ∈ S, b j) • ∏ j ∈ Sᶜ, L j else 0 := by
    rw [Finset.prod_smul,prod_const,← map_prod,smul_mul_assoc,mul_comm (Polynomial.X^_),
      AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_C_mul_X_pow]
    by_cases hs : S.card = r <;> simp [hs,Ne.symm,compl_eq_univ_sdiff]
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  simp_rw [h]
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

def restrictParent (p : Parent K (k+r)) (S : Expansion.Level (k+r) r) : Parent K k :=
  fun i => projected k r (p (S.valᶜ.orderIsoOfFin (by
    rw [card_compl,Fintype.card_fin,S.property]; omega) i).val)

theorem remove_term (p : Parent K (k+r)) :
    remove K k r (term p).val =
      ∑ S : Expansion.Level (k+r) r, (∏ j ∈ S.val, tail k r (p j)) •
        (term (restrictParent p S)).val := by
  change (blockMap K k r _).coeff r = _
  rw [term_apply,map_prod]
  simp_rw [block_linear,add_comm (Polynomial.C _) (_ • Polynomial.X)]
  rw [coeff_expansion]
  apply sum_congr rfl
  intro S _
  congr 1
  let e := (S.valᶜ.orderIsoOfFin (show S.valᶜ.card = k by
    rw [card_compl,Fintype.card_fin,S.property]; omega)).toEquiv
  rw [term_apply,← prod_coe_sort]
  exact (Equiv.prod_comp e (fun j => (linear K k (projected k r (p j.val))).val)).symm

theorem remove_locus {p : Poly K (k+r)} (hp : p ∈ exactLocus K (k+r) m false) :
    remove K k r p ∈ exactLocus K k ((k+r).choose r*m) false := by
  obtain ⟨u,hu,P,_,rfl⟩ := hp
  let w := fun x : Fin u × Expansion.Level (k+r) r =>
    P.w x.1 * ∏ j ∈ x.2.val, tail k r (P.L x.1 j)
  let L := fun x : Fin u × Expansion.Level (k+r) r => restrictParent (P.L x.1) x.2
  have hh := realize w L (m := (k+r).choose r*m) (by
    rw [Fintype.card_prod,Fintype.card_fin,Expansion.level_size,mul_comm]
    exact Nat.mul_le_mul_left _ hu)
  rw [Fintype.sum_prod_type] at hh
  simpa only [tableValue,PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    map_sum,map_smul,remove_term,Finset.smul_sum,smul_smul,w,L] using hh

theorem ordinary_down (h : Ordinary K (k+r) m) : Ordinary K k ((k+r).choose r*m) := by
  unfold Ordinary
  rw [← remove_target K k r]
  exact remove_locus h

theorem border_down (h : Border K (k+r) m) : Border K k ((k+r).choose r*m) := by
  unfold Border
  rw [← remove_target K k r]
  exact closed_map _ (fun _ hp => subset_closed _ (remove_locus hp)) h


section Curves
variable [Infinite K]

def atScalar (p : Polynomial (Poly K k)) (t : K) := Polynomial.eval (C t) p

omit [Infinite K] in
theorem curve_test (q : Polynomial (Poly K k)) {f : Poly K k → K} (h : Test f) :
    ∃ p : Polynomial K, ∀ t : K, p.eval t = f (atScalar q t) := by
  induction h with
  | const c => exact ⟨Polynomial.C c,fun t => Polynomial.eval_C⟩
  | coord L =>
    refine ⟨∑ i ∈ q.support, Polynomial.C (L (q.coeff i)) * Polynomial.X^i,fun t => ?_⟩
    rw [atScalar,Polynomial.eval_eq_sum (p := q),Polynomial.sum_def]
    dsimp only
    rw [map_sum]
    change (Polynomial.evalRingHom t) _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [← map_pow,mul_comm (q.coeff i),← MvPolynomial.smul_eq_C_mul,map_smul]
    change Polynomial.eval t (Polynomial.C (L (q.coeff i)) * Polynomial.X^i) =
      t^i * L (q.coeff i)
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,mul_comm]
  | add _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨r,hr⟩ := hb
    exact ⟨p+r,fun t => by rw [Polynomial.eval_add,hp,hr]⟩
  | mul _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨r,hr⟩ := hb
    exact ⟨p*r,fun t => by rw [Polynomial.eval_mul,hp,hr]⟩

theorem curve_zero (q : Polynomial (Poly K k)) (S : Set (Poly K k))
    (hs : ∀ t : K, t ≠ 0 → atScalar q t ∈ S) : atScalar q 0 ∈ zcl K S := by
  intro f hf hv
  obtain ⟨p,hp⟩ := curve_test q hf
  have he : p * Polynomial.X = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_zero,hp]
    by_cases h : t = 0
    · rw [h,mul_zero]
    rw [hv _ (hs t h),zero_mul]
  have hz := (mul_eq_zero.mp he).resolve_right Polynomial.X_ne_zero
  rw [← hp,hz,Polynomial.eval_zero]

omit [Infinite K] in
theorem curve_sum (s : Finset (Fin m)) (q : Fin m → Polynomial (Poly K k))
    (w : Fin m → K) (t : K) :
    atScalar (∑ i ∈ s, w i • q i) t = ∑ i ∈ s, w i • atScalar (q i) t := by
  change Polynomial.evalRingHom (C t) _ = _
  rw [map_sum]
  exact sum_congr rfl fun i _ => Polynomial.eval_smul _ _ _

end Curves

def pencil (v : Parent K k) (b : Fin k → K) (z : Poly K k) :=
  ∏ i, (Polynomial.C (linear K k (v i)).val + Polynomial.C (b i • z) * Polynomial.X)

theorem pencil_zero (v : Parent K k) (b : Fin k → K) (z : Poly K k) :
    (pencil v b z).coeff 0 = (term v).val := by
  rw [Polynomial.coeff_zero_eq_eval_zero,pencil,Polynomial.eval_prod]
  simp [term_apply]

theorem pencil_one (v : Parent K k) (b : Fin k → K) (z : Poly K k) :
    (pencil v b z).coeff 1 = z * (pencil v b 1).coeff 1 := by
  unfold pencil
  generalize (univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.coeff_one]
  | @insert i s h ih =>
    rw [prod_insert h,prod_insert h,add_mul,add_mul,Polynomial.coeff_add,Polynomial.coeff_add]
    rw [mul_assoc _ Polynomial.X, mul_assoc _ Polynomial.X,
      Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul,Polynomial.coeff_X_mul,ih]
    have hz (a : Poly K k) :
        (∏ j ∈ s, (Polynomial.C (linear K k (v j)).val +
          Polynomial.C (b j • a)*Polynomial.X)).coeff 0 =
          ∏ j ∈ s, (linear K k (v j)).val := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp
    rw [hz,hz]
    simp only [MvPolynomial.smul_eq_C_mul]
    ring

theorem pencil_eval (v : Parent K k) (b : Fin k → K) (u : Cell k → K) (t : K) :
    atScalar (pencil v b (linear K k u).val) t =
      (term (fun j => v j + (t*b j) • u)).val := by
  rw [atScalar,pencil,Polynomial.eval_prod,term_apply]
  apply prod_congr rfl
  intro i _
  simp only [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
    map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,MvPolynomial.smul_eq_C_mul,
    map_mul]
  ring


def difference (v : Parent K k) (b : Fin k → K) (u : Cell k → K) (c : K) :=
  (pencil v b (linear K k u).val).divX + Polynomial.C (c • (term v).val)

theorem diff_origin (v : Parent K k) (b : Fin k → K) (u : Cell k → K) (c : K) :
    atScalar (difference v b u c) 0 = c • (term v).val +
      (linear K k u).val * (pencil v b 1).coeff 1 := by
  rw [atScalar,map_zero,← Polynomial.coeff_zero_eq_eval_zero,difference,Polynomial.coeff_add,
    Polynomial.coeff_divX,Polynomial.coeff_C,zero_add,pencil_one]
  simp [add_comm]

theorem diff_eval (v : Parent K k) (b : Fin k → K) (u : Cell k → K) (c t : K) (ht : t ≠ 0) :
    atScalar (difference v b u c) t =
      t⁻¹ • (term (fun j => v j + (t*b j) • u)).val + (c-t⁻¹) • (term v).val := by
  let P := pencil v b (linear K k u).val
  have he := congrArg (atScalar · t) (Polynomial.divX_mul_X_add P)
  simp only [atScalar,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_X] at he
  rw [show P.coeff 0 = (term v).val from pencil_zero ..] at he
  have hh : t • P.divX.eval (C t) = atScalar P t - (term v).val := by
    rw [MvPolynomial.smul_eq_C_mul,mul_comm,eq_sub_iff_add_eq]
    exact he
  have hd : P.divX.eval (C t) = t⁻¹ • (atScalar P t - (term v).val) := by
    rw [← hh,inv_smul_smul₀ ht]
  rw [atScalar,difference,Polynomial.eval_add,Polynomial.eval_C]
  change P.divX.eval (C t) + _ = _
  rw [hd,show atScalar P t = _ from pencil_eval v b u t,smul_sub,sub_smul]
  abel

def first (p : Parent K (k+1)) := projected k 1 (p 0)
def restParent (p : Parent K (k+1)) : Parent K k := fun j => projected k 1 (p j.succ)
def slope (p : Parent K (k+1)) (j : Fin k) := tail k 1 (p j.succ)
def arc (p : Parent K (k+1)) :=
  difference (restParent p) (slope p) (first p) (tail k 1 (p 0))

theorem tail_pencil (p : Parent K (k+1)) :
    (∏ j : Fin k, blockMap K k 1 (linear K (k+1) (p j.succ)).val) =
      pencil (restParent p) (slope p) 1 := by
  apply prod_congr rfl
  intro j _
  rw [block_linear,Polynomial.C_mul']
  simp [restParent,slope,smul_assoc]

theorem arc_origin (p : Parent K (k+1)) :
    atScalar (arc p) 0 = remove K k 1 (term p).val := by
  rw [arc,diff_origin]
  change _ = (blockMap K k 1 (term p).val).coeff 1
  rw [term_apply p,map_prod,Fin.prod_univ_succ,tail_pencil,block_linear,add_mul,
    Polynomial.coeff_add,Polynomial.coeff_C_mul,smul_mul_assoc,
    AddMonoidAlgebra.coeff_smul_apply,Polynomial.coeff_X_mul,pencil_zero,add_comm]
  rfl

theorem arc_locus {u : ℕ} (T : Table K (k+1) u) (t : K) (ht : t ≠ 0) :
    (∑ i, T.w i • atScalar (arc (T.L i)) t) ∈ exactLocus K k (2*u) false := by
  let w := fun x : Fin u × Bool => T.w x.1 *
    if x.2 then t⁻¹ else (tail k 1 (T.L x.1 0) - t⁻¹)
  let L := fun x : Fin u × Bool => if x.2 then
      (fun j => restParent (T.L x.1) j + (t*slope (T.L x.1) j) • first (T.L x.1))
    else restParent (T.L x.1)
  have h := realize w L (m := 2*u) (by simp [mul_comm])
  rw [Fintype.sum_prod_type] at h
  simpa only [arc,diff_eval _ _ _ _ t ht,smul_add,smul_smul,w,L,Fintype.sum_bool,
    Bool.false_eq_true,↓reduceIte] using h

theorem one_step [Infinite K] {p : Poly K (k+1)} (hp : p ∈ exactLocus K (k+1) m false) :
    remove K k 1 p ∈ zcl K (exactLocus K k (2*m) false) := by
  obtain ⟨u,hu,T,_,rfl⟩ := hp
  let q := ∑ i, T.w i • arc (T.L i)
  have h : atScalar q 0 ∈ zcl K (exactLocus K k (2*m) false) := by
    apply curve_zero
    intro t ht
    unfold q
    rw [curve_sum]
    exact locus_mono (Nat.mul_le_mul_left 2 hu) (arc_locus T t ht)
  unfold q at h
  rw [curve_sum] at h
  simpa only [arc_origin,tableValue,PermR90P5Border.eval,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,map_sum,map_smul] using h

theorem border_step [Infinite K] (h : Border K (k+1) m) : Border K k (2*m) := by
  unfold Border
  rw [← remove_target K k 1]
  exact closed_map _ (fun _ hp => one_step hp) h

theorem border_pow [CharZero K] (h : Border K (k+r) m) : Border K k (2^r*m) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  induction r generalizing m with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ,mul_assoc]
    exact ih (border_step (k := k+r) h)

end Lift

namespace Flatten
open Rank Expansion Finset
variable {K : Type*} [Field K] {n d m : ℕ}

theorem pairing_exists (p : Boards n d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ i ∈ p.2.val ↔ i ∈ p.1.val := by
  let e : ↥p.1.val ≃ ↥p.2.val :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe,p.1.property,p.2.property])
  let f : {i // i ∉ p.1.val} ≃ {i // i ∉ p.2.val} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl]
      simp only [Fintype.card_coe,p.1.property,p.2.property])
  let σ := ((Equiv.sumCompl (· ∈ p.1.val)).symm.trans (Equiv.sumCongr e f)).trans
    (Equiv.sumCompl (· ∈ p.2.val))
  refine ⟨σ,fun i => ?_⟩
  by_cases h : i ∈ p.1.val
  · simp only [σ,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_pos h,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact iff_of_true (e ⟨i,h⟩).property h
  · simp only [σ,Equiv.trans_apply,Equiv.sumCompl_symm_apply_of_neg h,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    exact iff_of_false (f ⟨i,h⟩).property h

def pair (p : Boards n d) := (pairing_exists p).choose

theorem matched (p : Boards n d) (i : Fin n) : pair p i ∈ p.2.val ↔ i ∈ p.1.val :=
  (pairing_exists p).choose_spec i

def front (K : Type*) [Field K] (p : Boards n d) (g : Cell n) : K :=
  if g.1 ∈ p.1.val ∧ pair p g.1 = g.2 then 1 else 0

def rest (K : Type*) [Field K] (p : Boards n d) (g : Cell n) : K :=
  if g.1 ∉ p.1.val ∧ pair p g.1 = g.2 then 1 else 0

def variableAt (K : Type*) [Field K] (p q : Boards n d) (g : Cell n) : Polynomial K :=
  Polynomial.C (front K p g) * Polynomial.X + Polynomial.C (rest K q g)

def read (K : Type*) [Field K] (p q : Boards n d) : Poly K n →ₗ[K] K :=
  (Polynomial.lcoeff K d).comp (MvPolynomial.aeval (variableAt K p q)).toLinearMap

def mat (d : ℕ) (P : Poly K n) : Matrix (Boards n d) (Boards n d) K :=
  Matrix.of fun p q => read K p q P

theorem diag (K : Type*) [Field K] (p : Boards n d) :
    read K p p (target K n).val = 1 := by
  change (MvPolynomial.aeval (variableAt K p p) _).coeff d = 1
  rw [target_apply,map_sum,sum_eq_single (pair p)]
  · rw [map_prod]
    have he (i : Fin n) : MvPolynomial.aeval (variableAt K p p) (MvPolynomial.X (R := K) (i,pair p i)) =
        if i ∈ p.1.val then Polynomial.X else 1 := by
      by_cases hi : i ∈ p.1.val <;> simp [variableAt,front,rest,hi]
    simp_rw [he]
    rw [prod_ite_mem,univ_inter,prod_const,p.1.property,Polynomial.coeff_X_pow]
    simp
  · intro σ _ hσ
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (show (⇑σ) ≠ ⇑(pair p) from fun h => hσ (Equiv.ext (congrFun h)))
    rw [map_prod]
    apply prod_eq_zero (mem_univ i)
    simp [variableAt,front,rest,Ne.symm hi]
  · simp

theorem equal_of_contribution {p q : Boards n d} (σ : Equiv.Perm (Fin n))
    (hn : ∀ i, variableAt K p q (i,σ i) ≠ 0) : p = q := by
  have hr : q.1.val ⊆ p.1.val := by
    intro i hi
    by_contra he
    exact hn i (by simp [variableAt,front,rest,hi,he])
  have hc : q.2.val ⊆ p.2.val := by
    intro j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    by_contra he
    have ha : ¬(i ∈ p.1.val ∧ pair p i = σ i) :=
      fun h => he (h.2 ▸ (matched p i).mpr h.1)
    have hb : ¬(i ∉ q.1.val ∧ pair q i = σ i) :=
      fun h => h.1 ((matched q i).mp (h.2.symm ▸ hj))
    exact hn i (by simp [variableAt,front,rest,ha,hb])
  exact Prod.ext (Subtype.ext (eq_of_subset_of_card_le hr (by rw [p.1.property,q.1.property])).symm)
    (Subtype.ext (eq_of_subset_of_card_le hc (by rw [p.2.property,q.2.property])).symm)

theorem target_matrix (K : Type*) [Field K] (n d : ℕ) :
    mat d (target K n).val = 1 := by
  ext p q
  rw [Matrix.one_apply,mat,Matrix.of_apply]
  split
  · subst q
    exact diag K p
  · rename_i hp
    change (MvPolynomial.aeval (variableAt K p q) _).coeff d = 0
    rw [target_apply,map_sum,sum_eq_zero,Polynomial.coeff_zero]
    intro σ _
    rw [map_prod]
    have hn : ¬∀ i, variableAt K p q (i,σ i) ≠ 0 := fun h => hp (equal_of_contribution σ h)
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    apply prod_eq_zero (mem_univ i)
    rw [MvPolynomial.aeval_X,hi]

def valAt (x v : Cell n → K) := ∑ g, v g * x g

theorem one_linear (p q : Boards n d) (v : Cell n → K) :
    MvPolynomial.aeval (variableAt K p q) (linear K n v).val =
    Polynomial.C (valAt (front K p) v) * Polynomial.X + Polynomial.C (valAt (rest K q) v) := by
  rw [linear_apply,map_sum,valAt,valAt,map_sum,map_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [map_smul,MvPolynomial.aeval_X,variableAt,map_mul,Polynomial.smul_eq_C_mul]
  ring

theorem read_term (p q : Boards n d) (v : Parent K n) :
    read K p q (term v).val =
      ∑ S : Level n d, (∏ j ∈ S.val, valAt (front K p) (v j)) *
        ∏ j ∈ S.valᶜ, valAt (rest K q) (v j) := by
  let b := fun j => valAt (front K p) (v j)
  let c := fun j => valAt (rest K q) (v j)
  change (MvPolynomial.aeval (variableAt K p q) _).coeff d = _
  rw [term_apply,map_prod]
  simp_rw [one_linear]
  rw [prod_add,← Polynomial.lcoeff_apply,map_sum]
  have he (S : Finset (Fin n)) :
      Polynomial.lcoeff K d ((∏ j ∈ S, Polynomial.C (b j)*Polynomial.X) *
        ∏ j ∈ univ \ S, Polynomial.C (c j)) =
        if S.card = d then (∏ j ∈ S, b j) * ∏ j ∈ Sᶜ, c j else 0 := by
    rw [Polynomial.lcoeff_apply,prod_mul_distrib,prod_const,← map_prod,← map_prod,
      mul_right_comm,← map_mul,Polynomial.coeff_C_mul_X_pow]
    by_cases hs : S.card = d <;> simp [hs,Ne.symm,compl_eq_univ_sdiff]
  change ∑ S ∈ univ.powerset, Polynomial.lcoeff K d ((∏ j ∈ S, Polynomial.C (b j)*Polynomial.X) *
        ∏ j ∈ univ \ S, Polynomial.C (c j)) = _
  simp_rw [he]
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

def left (d : ℕ) (T : Table K n m) : Matrix (Boards n d) (Fin m × Level n d) K :=
  Matrix.of fun p u => T.w u.1 * ∏ j ∈ u.2.val, valAt (front K p) (T.L u.1 j)

def right (d : ℕ) (T : Table K n m) : Matrix (Fin m × Level n d) (Boards n d) K :=
  Matrix.of fun u q => ∏ j ∈ u.2.valᶜ, valAt (rest K q) (T.L u.1 j)

theorem factorization (d : ℕ) (T : Table K n m) :
    mat d (tableValue T) = left d T * right d T := by
  ext p q
  simp only [mat,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,tableValue,
    PermR90P5Border.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    read_term,smul_eq_mul,mul_sum,left,right,mul_assoc]

theorem rank_bound (d : ℕ) (T : Table K n m) :
    (mat d (tableValue T)).rank ≤ m * n.choose d := by
  rw [factorization]
  apply (Matrix.rank_mul_le_left _ _).trans
  simpa only [Fintype.card_prod,Fintype.card_fin,level_size] using
    Matrix.rank_le_card_width (left d T)

section Tests
variable {U ι : Type*} [AddCommGroup U] [Module K U]

theorem test_sum (s : Finset ι) (f : ι → U → K) (h : ∀ i, Test (f i)) :
    Test (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Test.const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact Test.add (h i) ih

theorem test_prod (s : Finset ι) (f : ι → U → K) (h : ∀ i, Test (f i)) :
    Test (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Test.const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact Test.mul (h i) ih

theorem test_det (K : Type*) [Field K] (n d : ℕ) :
    Test (fun P : Poly K n => (mat d P).det) := by
  simp only [Matrix.det_apply']
  apply test_sum univ (fun σ P => ((↑(Equiv.Perm.sign σ) : ℤ) : K) *
    ∏ i : Boards n d, mat d P (σ i) i)
  intro σ
  apply Test.mul (Test.const _)
  exact test_prod univ (fun i P => read K (σ i) i P) (fun i => Test.coord _)
end Tests

theorem binomial (d : ℕ) (hb : Border K n m) : n.choose d ≤ m := by
  by_contra! h
  have hz : (mat d (target K n).val).det = 0 := by
    apply hb _ (test_det K n d)
    rintro _ ⟨u,hu,T,_,rfl⟩
    by_contra ha
    have hi := (Matrix.isUnit_iff_isUnit_det (mat d (tableValue T))).mpr (isUnit_iff_ne_zero.mpr ha)
    have hr := rank_bound d T
    rw [Matrix.rank_of_isUnit _ hi] at hr
    simp only [Boards,Fintype.card_prod,level_size] at hr
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (hu.trans_lt h) (by omega))) hr
  rw [target_matrix,Matrix.det_one] at hz
  exact one_ne_zero hz

theorem border_bound (hn : 5 ≤ n) (hb : Border K n m)
    (arc : Border K n m → ∀ t, t ≤ n → M n (n/2) + 2*t ≤ m →
      n*t < (n/2)^2 → Nonempty (Cut n (n/2) m t 0)) :
    closed n ≤ m := lower_all hn (binomial _ hb) (arc hb)

end Flatten

namespace Partial
open Finset
variable {K : Type*} [Field K] {n k r d : ℕ}

theorem project_sum {ι : Type*} (s : Finset ι) (H : ι → (Fin n → K) → K)
    (Y : Fin r → Fin n → K) :
    project r (fun a => ∑ i ∈ s, H i a) Y = ∑ i ∈ s, project r (H i) Y := by
  simp only [project,mul_sum]
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

theorem block_smul {H : (Fin n → K) → K} (h : Block d H) (a : Fin n → K) (t : K) :
    H (fun i => t*a i) = t^d * H a := by
  obtain ⟨m,c,w,h⟩ := h
  rw [h,h,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  ring

theorem polynomial_separate [Infinite K] (s : Finset ℕ) (f g : ℕ → K)
    (he : ∀ t : K, ∑ i ∈ s, f i * t^i = ∑ i ∈ s, g i * t^i)
    (hd : d ∈ s) : f d = g d := by
  let P := fun u : ℕ → K => ∑ i ∈ s, Polynomial.C (u i) * Polynomial.X^i
  have hp : P f = P g := by
    apply Polynomial.funext
    intro t
    simpa [P,Polynomial.eval_finsetSum] using he t
  have hc (u) : (P u).coeff d = u d := by
    simp only [P,← Polynomial.lcoeff_apply,map_sum]
    simp [hd]
  rw [← hc f,hp,hc]

theorem ungraded [CharZero K] (hr : 0 < r) (s : Finset ℕ)
    (H T : ℕ → (Fin n → K) → K)
    (hH : ∀ i ∈ s, Block i (H i)) (hT : ∀ i ∈ s, Block i (T i)) :
    project r (fun a => ∑ i ∈ s, H i a) = project r (fun a => ∑ i ∈ s, T i a) ↔
      ∀ i ∈ s, visible r i → H i = T i := by
  constructor
  · intro he i hi hv
    funext a
    have hd (F : ℕ → (Fin n → K) → K) (hF : ∀ j ∈ s, Block j (F j)) (t : K) :
        project r (fun b => ∑ j ∈ s, F j b) (fun _ l => t*a l) =
        ∑ j ∈ s, ((countGood K r j : K)*F j a)*t^j := by
      rw [project_sum]
      apply sum_congr rfl
      intro j hj
      rw [diagonal (hF j hj),block_smul (hF j hj)]
      ring
    have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    have hle := polynomial_separate s (fun j => (countGood K r j : K)*H j a)
      (fun j => (countGood K r j : K)*T j a) (fun t => by
        rw [← hd H hH t,← hd T hT t,he]) hi
    exact mul_left_cancel₀ (show (countGood K r i : K) ≠ 0 by
      exact_mod_cast (countGood_pos K hr hv).ne') hle
  · intro he
    funext Y
    rw [project_sum,project_sum]
    apply sum_congr rfl
    intro i hi
    by_cases hv : visible r i
    · rw [he i hi hv]
    rw [invisible (hH i hi) hv,invisible (hT i hi) hv]

theorem last_word [CharZero K] (w : Fin r → Fin n) (Y : Fin r → Fin n → K) :
    project r (fun a => ∏ j, a (w j)) Y =
      ∑ σ : Equiv.Perm (Fin r), ∏ i, Y i (w (σ i)) := by
  rw [project_word,sum_filter]
  symm
  let f := fun σ : Equiv.Perm (Fin r) => (⇑σ.symm)
  have hf : Function.Injective f := fun σ τ h =>
    by simpa only [Equiv.symm_symm] using congrArg Equiv.symm (show σ.symm = τ.symm from Equiv.ext (congrFun h))
  apply Fintype.sum_of_injective f hf
  · intro t ht
    apply ite_eq_right
    intro hg
    have hb := (Fintype.bijective_iff_surjective_and_card t).mpr ⟨good_surjective hg,rfl⟩
    exact ht ⟨(Equiv.ofBijective t hb).symm,rfl⟩
  · intro σ
    have hg : Good K (f σ) := by
      intro u
      have hh (i) : sign K u i ^ 2 = 1 := by unfold sign; split <;> simp
      rw [factor,show (∏ j, sign K u (f σ j)) = ∏ i, sign K u i from
        Equiv.prod_comp σ.symm (sign K u),← sq,← prod_pow]
      simp [hh]
    rw [ite_eq_left hg]
    simpa [f] using (Equiv.prod_comp σ (fun j => Y (f σ j) (w j)))

def minor (X : Fin k → Fin (k+r) → K) (s : Lift.Block k r) :=
  ∑ σ : Equiv.Perm (Fin k), ∏ i, X i (Lift.front s (σ i)).val

def prescribed (X : Fin k → Fin (k+r) → K) (a : Fin (k+r) → K) :=
  ∑ s : Lift.Block k r, minor X s * ∏ i, a (Lift.back s i).val

def permanent (X : Fin k → Fin (k+r) → K) (Y : Fin r → Fin (k+r) → K) :=
  ∑ σ : Equiv.Perm (Fin (k+r)), ∏ i, Fin.append X Y i (σ i)

theorem prescribed_block (X : Fin k → Fin (k+r) → K) : Block r (prescribed X) := by
  let e := (Fintype.equivFin (Lift.Block k r)).symm
  refine ⟨_,fun i => minor X (e i),fun i j => (Lift.back (e i) j).val,fun a => ?_⟩
  exact (Equiv.sum_comp e (fun s => minor X s * ∏ j, a (Lift.back s j).val)).symm

theorem prescribed_project [CharZero K] (X : Fin k → Fin (k+r) → K) :
    project r (prescribed X) = permanent X := by
  funext Y
  let e := Equiv.ofBijective _ (Lift.shuffle_bij k r)
  rw [permanent,← Equiv.sum_comp e
    (fun σ : Equiv.Perm (Fin (k+r)) => ∏ i, Fin.append X Y i (σ i))]
  change project r (fun a => ∑ s : Lift.Block k r, minor X s *
    ∏ j, a (Lift.back s j).val) Y = ∑ u : Lift.Data k r,
      ∏ i, Fin.append X Y i (Lift.shuffle u i)
  rw [project_sum,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  have hm (c : K) (F : (Fin (k+r) → K) → K) :
      project r (fun a => c * F a) Y = c * project r F Y := by
    rw [project,project,← mul_div_assoc,mul_sum]
    exact congrArg (· / (2:K)^r) (sum_congr rfl (fun _ _ => by ring))
  rw [hm,last_word,minor,sum_mul,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  rw [mul_sum]
  apply sum_congr rfl
  intro τ _
  simp only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Lift.shuffle_left,Lift.shuffle_right]

theorem rectangular_iff [CharZero K] (hr : 0 < r) (X : Fin k → Fin (k+r) → K)
    (s : Finset ℕ) (hs : r ∈ s) (H : ℕ → (Fin (k+r) → K) → K)
    (hH : ∀ i ∈ s, Block i (H i)) :
    project r (fun a => ∑ i ∈ s, H i a) = permanent X ↔
      H r = prescribed X ∧ ∀ j, 0 < j → r+2*j ∈ s → H (r+2*j) = 0 := by
  let T := fun i => if i = r then prescribed X else 0
  have hT (i) (_ : i ∈ s) : Block i (T i) := by
    by_cases hi : i = r
    · subst i
      simpa [T] using prescribed_block X
    simp only [T,ite_eq_right hi]
    exact ⟨0,Fin.elim0,Fin.elim0,fun _ => by simp⟩
  have he : (fun a => ∑ i ∈ s, T i a) = prescribed X := by
    funext a
    simp [T,ite_apply,hs]
  rw [← prescribed_project X,← he,ungraded hr s H T hH hT,he]
  constructor
  · intro h
    refine ⟨by simpa [T] using h r hs ⟨0,by simp⟩,fun j hj hj' => ?_⟩
    simpa [T,hj.ne'] using h _ hj' ⟨j,rfl⟩
  · rintro ⟨hl,hh⟩ _ hi ⟨j,rfl⟩
    by_cases hj : j = 0
    · simpa [hj,T] using hl
    simpa [T,hj] using hh j (by omega) hi

end Partial


namespace Expansion
open Finset Module LinearMap
variable {n d t a m : ℕ}

abbrev Cells (n : ℕ) := Fin n → Finset (Fin n)

def Fits (T : Cells n) (p : Boards n d) := ∀ i ∈ p.1.val, p.2.val ⊆ T i

def area (T : Cells n) := ∑ i, (T i).card

def countRows (d : ℕ) (T : Cells n) :=
  ∑ i : Fin n, i.val.choose (d-1) * (T i).card.choose d

theorem area_needed (T : Cells n) (p : Boards n d) (hp : Fits T p) : d^2 ≤ area T := by
  calc
    d^2 = ∑ _ ∈ p.1.val, d := by rw [sum_const,p.1.property,smul_eq_mul,sq]
    _ ≤ ∑ i ∈ p.1.val, (T i).card := sum_le_sum fun i hi => by
      simpa only [p.2.property] using card_le_card (hp i hi)
    _ ≤ area T := sum_le_sum_of_subset (subset_univ _)

theorem no_board (T : Cells n) (s : Finset (Boards n d)) (hs : ∀ p ∈ s, Fits T p)
    (ht : area T ≤ n*t) (h : n*t < d^2) : s.card ≤ 0 := by
  by_contra! hn
  obtain ⟨p,hp⟩ := card_pos.mp hn
  exact h.not_ge ((area_needed T p (hs _ hp)).trans ht)

def lastRow (hd : 0 < d) (p : Boards n d) :=
  p.1.val.max' (card_pos.mp (p.1.property.symm ▸ hd))

theorem last_mem (hd : 0 < d) (p : Boards n d) : lastRow hd p ∈ p.1.val :=
  max'_mem _ _

theorem last_fibre (hd : 0 < d) (T : Cells n) (s : Finset (Boards n d))
    (hs : ∀ p ∈ s, Fits T p) (i : Fin n) :
    (s.filter (fun p => lastRow hd p = i)).card ≤ i.val.choose (d-1) * (T i).card.choose d := by
  let f (p : Boards n d) := (p.1.val.erase i,p.2.val)
  let S := s.filter (fun p => lastRow hd p = i)
  have hm (p : Boards n d) (hp : p ∈ S) : i ∈ p.1.val :=
    (mem_filter.mp hp).2 ▸ last_mem hd p
  have inj : Set.InjOn f S := by
    intro p hp q hq he
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (congrArg Prod.snd he))
    rw [← insert_erase (hm p hp),← insert_erase (hm q hq)]
    exact congrArg (insert i) (congrArg Prod.fst he)
  have sub : S.image f ⊆ ((Iio i).powersetCard (d-1)) ×ˢ ((T i).powersetCard d) := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨?_,?_⟩,mem_powersetCard.mpr
      ⟨hs p (mem_filter.mp hp).1 i (hm p hp),p.2.property⟩⟩
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      apply mem_Iio.mpr
      apply lt_of_le_of_ne _ hne
      rw [← (mem_filter.mp hp).2]
      exact le_max' _ _ hj
    · change (p.1.val.erase i).card = _
      rw [card_erase_of_mem (hm p hp),p.1.property]
  have hc := card_le_card sub
  rw [card_image_of_injOn inj,card_product,card_powersetCard,card_powersetCard,Fin.card_Iio] at hc
  exact hc

theorem board_count (hd : 0 < d) (T : Cells n) (s : Finset (Boards n d))
    (hs : ∀ p ∈ s, Fits T p) : s.card ≤ countRows d T := by
  have hm := sum_card_fiberwise_eq_card_filter s univ (lastRow hd)
  simp only [mem_univ, filter_true] at hm
  rw [← hm]
  exact sum_le_sum fun i _ => last_fibre hd T s hs i

def sorted (T : Cells n) := Antitone fun i => (T i).card

theorem ten_board_count (T : Cells 10) (s : Finset (Boards 10 5))
    (hs : ∀ p ∈ s, Fits T p) (ha : area T ≤ 40) (h : sorted T) : s.card ≤ 56 := by
  apply (board_count (by decide) T s hs).trans
  let u := fun i => (T i).card
  have hs' : u 9 ≤ u 8 ∧ u 8 ≤ u 7 ∧ u 7 ≤ u 6 ∧ u 6 ≤ u 5 ∧ u 5 ≤ u 4 :=
    ⟨h (by decide),h (by decide),h (by decide),h (by decide),h (by decide)⟩
  have ha' : 5*u 4+u 5+u 6+u 7+u 8+u 9 ≤ 40 := by
    have h0 : u 4 ≤ u 0 := h (by decide)
    have h1 : u 4 ≤ u 1 := h (by decide)
    have h2 : u 4 ≤ u 2 := h (by decide)
    have h3 : u 4 ≤ u 3 := h (by decide)
    change ∑ i, u i ≤ 40 at ha
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero] at ha
    change u 0+(u 1+(u 2+(u 3+(u 4+(u 5+(u 6+(u 7+(u 8+u 9)))))))) ≤ 40 at ha
    omega
  have he : countRows 5 T = boards10 (u 4) (u 5) (u 6) (u 7) (u 8) (u 9) := by
    unfold countRows
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
    change 0*(u 0).choose 5+(0*(u 1).choose 5+(0*(u 2).choose 5+(0*(u 3).choose 5+
      (1*(u 4).choose 5+(5*(u 5).choose 5+(15*(u 6).choose 5+(35*(u 7).choose 5+
      (70*(u 8).choose 5+126*(u 9).choose 5)))))))) = _
    simp [boards10,add_assoc]
  rw [he]
  exact boards10_max hs' ha'

end Expansion


namespace Expansion
open Finset Module LinearMap
variable {K U V : Type*} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {n d m t a : ℕ}

/-- Special fibre of a t-parent subbatch, recording only boards that occur in the intersection. -/
structure SmallBatch (n d t : ℕ) (E W : Submodule K U) where
  sub : Submodule K U
  inclusion : sub ≤ E
  dimension : finrank K sub = t*C n d
  cells : Cells n
  size : area cells ≤ n*t
  order : sorted cells
  hits : Finset (Boards n d)
  support : ∀ p ∈ hits, Fits cells p
  bound : hit sub W ≤ hits.card

theorem small_leak {E W : Submodule K U} (s : SmallBatch n d t E W) (h : s.hits.card ≤ a) :
    t*C n d ≤ leak E W + a := by
  rw [← s.dimension,← leak_hit s.sub W]
  exact Nat.add_le_add (leak_mono W s.inclusion) (s.bound.trans h)

structure Fibre (K U V : Type*) [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (n d m t : ℕ) where
  W : Submodule K U
  Z : Submodule K V
  I : Submodule K U
  J : Submodule K U
  H : Submodule K V
  Θ : Dual K U →ₗ[K] V
  dimW : finrank K W = C n d ^ 2
  kernel : ker Θ = W.dualAnnihilator
  image : range Θ ≤ Z
  restrict : ∀ f ∈ J.dualAnnihilator, Θ f ∈ H
  dimI : finrank K I + (M n d+t)*C n d ≤ m*C n d
  dimJ : finrank K J ≤ (M n d+t)*C n d
  smallI : SmallBatch n d t I W
  smallJ : SmallBatch n d t J W
  x : Finset (Boards n d)
  y : Finset (Boards n d)
  top : hit H Z ≤ x.card
  bot : y.card ≤ hit I W
  cover : Covers x y

def makeCut (F : Fibre K U V n d m t) (hi : F.smallI.hits.card ≤ a)
    (hj : F.smallJ.hits.card ≤ a) : Cut n d m t a where
  x := F.x
  y := F.y
  shadow := F.cover
  right := hit F.J F.W
  complement := by
    rw [← F.dimW]
    exact (complementary F.Θ F.J F.W F.H F.Z F.kernel F.image F.restrict).trans
      (Nat.add_le_add_right F.top _)
  capRight := by
    have := leak_hit F.J F.W
    have := small_leak F.smallJ hj
    have := F.dimJ
    omega
  capLeft := by
    have := leak_hit F.I F.W
    have := small_leak F.smallI hi
    have := F.dimI
    have := F.bot
    omega

theorem from_fibre (hn : 5 ≤ n) (hd : d = n/2) (F : Fibre K U V n d m (small n d)) :
    closed n ≤ m := by
  have he := small_area hn hd
  let u := makeCut F (no_board _ _ F.smallI.support F.smallI.size he)
    (no_board _ _ F.smallJ.support F.smallJ.size he)
  subst d
  exact closed_from_cut hn rfl u

theorem ten_from_fibre (F : Fibre K U V 10 5 m 4) :
    (2336 : ℚ)/9 ≤ m ∧ 260 ≤ m ∧ G 9 < m := by
  let u := makeCut F (ten_board_count _ _ F.smallI.support F.smallI.size F.smallI.order)
    (ten_board_count _ _ F.smallJ.support F.smallJ.size F.smallJ.order)
  exact ⟨ten_rational u,ten_lower u,gap9 u⟩

end Expansion


namespace Geometry
open Rank LinearMap Module Finset Tangent Tangent.Physical
variable {K : Type*} [Field K] {n : ℕ}

section Tests
variable {U : Type*} [AddCommGroup U] [Module K U]

def LinearPart (x : U) (f : U → K) (L : Dual K U) :=
  ∀ v, ∃ p : Polynomial K, p.coeff 0 = f x ∧ p.coeff 1 = L v ∧
    ∀ t : K, p.eval t = f (x + t • v)

theorem linear_part (x : U) {f : U → K} (hf : Test f) :
    ∃ L, LinearPart x f L := by
  induction hf with
  | const c =>
    exact ⟨0,fun _ => ⟨Polynomial.C c,by simp,by simp,by simp⟩⟩
  | coord L =>
    refine ⟨L,fun v => ⟨Polynomial.C (L x) + Polynomial.C (L v)*Polynomial.X,
      by simp,by simp,fun t => ?_⟩⟩
    dsimp only
    rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,map_add,map_smul,smul_eq_mul,mul_comm (L v)]
  | add _ _ hi hj =>
    obtain ⟨L,hL⟩ := hi
    obtain ⟨M,hM⟩ := hj
    refine ⟨L+M,fun v => ?_⟩
    obtain ⟨p,hp,hp',ep⟩ := hL v
    obtain ⟨q,hq,hq',eq⟩ := hM v
    exact ⟨p+q,by simp [hp,hq],by simp [hp',hq'],by simp [ep,eq]⟩
  | @mul f g _ _ hi hj =>
    obtain ⟨L,hL⟩ := hi
    obtain ⟨M,hM⟩ := hj
    refine ⟨f x • M + g x • L,fun v => ?_⟩
    obtain ⟨p,hp,hp',ep⟩ := hL v
    obtain ⟨q,hq,hq',eq⟩ := hM v
    refine ⟨p*q,by simp [hp,hq],?_,by simp [ep,eq]⟩
    rw [Polynomial.coeff_mul,show antidiagonal 1 = ({(0,1),(1,0)} : Finset (ℕ × ℕ)) by decide]
    simp [hp,hp',hq,hq',mul_comm]

def zTangent (K : Type*) [Field K] {U : Type*} [AddCommGroup U] [Module K U]
    (S : Set U) (x : U) : Submodule K U where
  carrier := {v | ∀ (f : U → K) (L : Dual K U), Test f → (∀ y ∈ S, f y = 0) →
    LinearPart x f L → L v = 0}
  zero_mem' := fun _ _ _ _ _ => map_zero _
  add_mem' := fun ha hb f L hf h hl => by rw [map_add,ha f L hf h hl,hb f L hf h hl,add_zero]
  smul_mem' := fun c _ ha f L hf h hl => by rw [map_smul,ha f L hf h hl,smul_zero]

theorem line_tangent [CharZero K] {S : Set U} {x v : U} (h : ∀ t : K, x + t • v ∈ S) :
    v ∈ zTangent K (zcl K S) x := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  intro f L _ hf hl
  obtain ⟨p,_,hp,he⟩ := hl v
  have hz : p = 0 := by
    apply Polynomial.funext
    intro t
    rw [he,hf _ (subset_closed S (h t)),Polynomial.eval_zero]
  rw [← hp,hz,Polynomial.coeff_zero]
end Tests

def secantTangent (K : Type*) [Field K] (n : ℕ) :=
  zTangent K (zcl K (exactLocus K n (G n) false)) (target K n).val

theorem transposed_sum (K : Type*) [Field K] [CharZero K] (hn : 0 < n) :
    (∑ s : SigmaN n, signWeight K s • (signTerm s (1 : Fin n → Kˣ) true).val) =
      (target K n).val := by
  have he := congrArg (MvPolynomial.rename (R := K) (Prod.swap : Cell n → Cell n))
    (glynn_sum K n hn)
  simp only [map_sum,map_smul,signTerm_apply,map_prod,MvPolynomial.rename_X,Prod.swap_prod_mk,
    Bool.false_eq_true,↓reduceIte,target_apply] at he
  simp only [signTerm_apply,↓reduceIte,target_apply]
  refine he.trans ?_
  let e := Equiv.inv (Equiv.Perm (Fin n))
  refine (Equiv.sum_comp e (fun σ : Equiv.Perm (Fin n) =>
    ∏ i, MvPolynomial.X (R := K) (σ i,i))).symm.trans ?_
  apply sum_congr rfl
  intro σ _
  simpa [e] using Equiv.prod_comp σ.symm
    (fun i => MvPolynomial.X (R := K) (i,σ i))

theorem weight_ne (K : Type*) [Field K] [CharZero K] (s : SigmaN n) :
    signWeight K s ≠ 0 := by
  unfold signWeight
  apply div_ne_zero _ (by exact_mod_cast (g_pos n).ne')
  exact prod_ne_zero_iff.mpr fun i _ => by unfold rowSign; split <;> simp

theorem single_line [CharZero K] (hn : 0 < n) (s : SigmaN n) (j : Fin n) (o : Bool)
    (v : Cell n → K) :
    (linear K n v).val * (∏ i ∈ univ.erase j,
      (linear K n (signParent s (1 : Fin n → Kˣ) o i)).val) ∈ secantTangent K n := by
  let L := fun u : SigmaN n => signParent u (1 : Fin n → Kˣ) o
  have hg : (∑ u, signWeight K u • (term (L u)).val) = (target K n).val := by
    cases o
    · exact glynn_sum K n hn
    · exact transposed_sum K hn
  apply line_tangent
  intro t
  let v' := L s j + (t/signWeight K s) • v
  let A := Function.update L s (Function.update (L s) j v')
  have ha := Lift.realize (signWeight K) A (m := G n) (sigmaCard n hn).le
  have hs (u : SigmaN n) (hu : u ≠ s) : A u = L u := by simp [A,hu]
  have h0 : ∑ u ∈ univ.erase s, signWeight K u • (term (A u)).val =
      ∑ u ∈ univ.erase s, signWeight K u • (term (L u)).val :=
    sum_congr rfl fun u hu => by rw [hs u (mem_erase.mp hu).1]
  have h1 : ∏ i ∈ univ.erase j, (linear K n (A s i)).val =
      ∏ i ∈ univ.erase j, (linear K n (L s i)).val :=
    prod_congr rfl fun i hi => by simp [A,(mem_erase.mp hi).1]
  rw [← add_sum_erase _ _ (mem_univ s),h0,term_apply,
    ← mul_prod_erase _ _ (mem_univ j),h1] at ha
  rw [← add_sum_erase _ _ (mem_univ s),term_apply,← mul_prod_erase _ _ (mem_univ j)] at hg
  rw [show A s j = v' by simp [A]] at ha
  unfold v' at ha
  rw [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,add_mul,
    smul_mul_assoc,smul_add,smul_smul,mul_div_cancel₀ _ (weight_ne K s),
    add_right_comm, hg] at ha
  exact ha

theorem tangent_homogeneous (K : Type*) [Field K] (n : ℕ) :
    secantTangent K n ≤ MvPolynomial.homogeneousSubmodule (Cell n) K n := by
  intro v hv α ha
  rw [Pi.one_def,← Finsupp.degree_eq_weight_one]
  by_contra hd
  let L : Dual K (Poly K n) := MvPolynomial.lcoeff K α
  have hl : LinearPart (target K n).val (fun z => L z) L := by
    intro y
    refine ⟨Polynomial.C (L (target K n).val) + Polynomial.C (L y)*Polynomial.X,
      by simp,by simp,fun t => ?_⟩
    dsimp only
    rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,map_add,map_smul,smul_eq_mul,mul_comm (L y)]
  apply ha
  refine hv _ L (Test.coord L) ?_ hl
  intro y hy
  apply hy _ (Test.coord L)
  rintro _ ⟨u,_,T,_,rfl⟩
  exact MvPolynomial.IsHomogeneous.coeff_eq_zero
    (PermR90P5Border.eval T.w T.L).property hd

theorem move_tangent [CharZero K] (hn : 0 < n) (s : SigmaN n) (j k : Fin n) (v : Fin n → K) :
    moveSlot s j k v ∈ secantTangent K n := by
  let c := fun g : Cell n => if g.2 = k then v g.1 else 0
  have hc : (linear K n c).val = column k v := by
    rw [linear_apply,Fintype.sum_prod_type]
    simp [c,ite_smul,column]
  have hs (i : Fin n) : (linear K n (signParent s (1 : Fin n → Kˣ) false i)).val =
      column i (rowSign K s) := by
    rw [linear_apply,Fintype.sum_prod_type]
    simp [signParent,ite_smul,column]
  simpa only [hc,hs,moveSlot] using single_line hn s j false c

theorem trans_tangent [CharZero K] (o j : Fin n) :
    transverse K o j ∈ secantTangent K n := by
  let s : SigmaN n := ⟨fun _ => true,fun _ _ => rfl⟩
  let c := fun g : Cell n => if g = (o,j) then (1:K) else 0
  have hc : (linear K n c).val = MvPolynomial.X (o,j) := by
    simp [linear_apply,c,ite_smul]
  have hs (i : Fin n) : (linear K n (signParent s (1 : Fin n → Kˣ) true i)).val =
      ∑ a, MvPolynomial.X (R := K) (i,a) := by
    rw [linear_apply,Fintype.sum_prod_type,sum_comm]
    simp [signParent,ite_smul,s,rowSign]
  simpa only [hc,hs,transverse] using single_line (Nat.zero_le _ |>.trans_lt o.isLt) s o true c

theorem augmented_le [CharZero K] (o : Fin n) :
    range (augmented K o) ≤ secantTangent K n := by
  rintro _ ⟨b,rfl⟩
  have hn := Nat.zero_le _ |>.trans_lt o.isLt
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · apply Submodule.sum_mem
      intro s _
      exact Submodule.sum_mem _ (fun j _ => move_tangent hn s j j _)
    · exact Submodule.sum_mem _ (fun _ _ => Submodule.sum_mem _ (fun _ _ => move_tangent hn _ _ _ _))
  · exact Submodule.sum_mem _ (fun _ _ => Submodule.smul_mem _ _ (trans_tangent o _))

theorem intrinsic_lower (K : Type*) [Field K] [CharZero K] (hn : 3 ≤ n) :
    total n + 1 ≤ finrank K (secantTangent K n) := by
  have : Module.Finite K (MvPolynomial.homogeneousSubmodule (Cell n) K n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ _ _)
  have : Module.Finite K (secantTangent K n) :=
    Module.Finite.of_injective (Submodule.inclusion (tangent_homogeneous K n))
      (Submodule.inclusion_injective _)
  let o : Fin n := ⟨0,by omega⟩
  rw [← augmented_rank K hn o]
  exact Submodule.finrank_mono (augmented_le o)

end Geometry
end PermR90P5Border
