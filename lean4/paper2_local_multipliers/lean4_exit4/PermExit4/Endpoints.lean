module
public import PermExit4.LayerDimension

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}
variable {A : Type*} {s : Finset A} {b : A → Finset J} {c : A → K}
  {x : Words J K}
variable [DecidableEq A] [Fintype A]

omit [Fintype J] [DecidableEq J] [Fintype A] in
theorem zero_boundary (f : Ops A J K) : boundaries f 1 = ⊥ := by
  apply bot_unique
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,y,hy,rfl⟩
  have e : y = 0 := funext fun S => hy S (Nat.zero_le _)
  simp [e,pairRel]

omit [DecidableEq A] in
theorem empty_blocks [IsEmpty J] (hc : ∑ i, c i = 1) :
    LinearMap.range (dOne (repeatOps (fun _ => (∅ : Finset J)) c)) = ⊤ ∧
    finrank K (LinearMap.ker (dOne (repeatOps (fun _ => (∅ : Finset J)) c))) =
      Fintype.card A - 1 := by
  let f := dOne (repeatOps (fun _ => (∅ : Finset J)) c)
  have hr : LinearMap.range f = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    refine ⟨fun _ => -x,?_⟩
    simp [f,dOne_apply,repeatOps,block,← sum_smul,hc]
  refine ⟨hr,?_⟩
  have h := f.finrank_range_add_finrank_ker
  rw [hr,finrank_top] at h
  have e : finrank K (Words J K) = 1 := by simp [Words]
  rw [e,Module.finrank_pi_fintype] at h
  simp [e] at h
  change finrank K (LinearMap.ker f) = _
  omega

variable [CharZero K]

theorem one_block [Unique A] (hk : 0 < k) (hb : ∀ i, 2*k = (b i).card)
    (hc : ∑ i, c i = ((k+1 : ℕ) : K))
    (g : A → Words J K) (hg : ∀ i, g i ∈ low J K (k+1))
    (he : dOne (repeatOps b c) g = 0) :
    g ∈ boundaries (repeatOps b c) (k+1) := by
  obtain ⟨v,⟨hv,hw⟩,_⟩ := short_normal_form
    (fun i j hn => (hn (Subsingleton.elim i j)).elim) hk hb g hg he
  have hz : v = 0 := by
    funext i
    have h1 := (central_iff.mp (hv i (Set.mem_univ _))).2.2.2
    have hi : c i = ((k+1 : ℕ) : K) := by rwa [Fintype.sum_unique, ← Unique.eq_default i] at hc
    rw [hi,Nat.cast_add,Nat.cast_one] at h1
    exact (smul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr (by simp))
  rwa [hz,sub_zero] at hw

theorem short_defect (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (a : A) (hb : (b a).card = 2*k) (hc : c a = k) :
    ∃ g : A → Words J K, (∀ i, g i ∈ low J K (k+1)) ∧ dOne (repeatOps b c) g = 0 ∧
      g ∉ boundaries (repeatOps b c) (k+1) := by
  have hlt : (2*k).choose (k+1) < (2*k).choose k := by
    have e := Nat.choose_succ_right_eq (2*k) k
    rw [show 2*k-k = k by omega] at e
    by_contra! h
    have h' := Nat.mul_le_mul_right (k+1) h
    rw [e,Nat.mul_succ] at h'
    have := Nat.choose_pos (by omega : k ≤ 2*k)
    omega
  have hn : central (b a) (c a) k ≠ ⊥ := by
    rw [ne_eq,← Submodule.finrank_eq_zero,hc,central_dimension K hb]
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨Pi.single a v,?_,?_,?_⟩
  · intro i
    rw [Pi.single_apply]
    split
    · exact (central_iff.mp hv).1
    · simp
  · rw [dOne_single]; exact central_cycle hv
  · intro h
    have h1 := boundary_level hp h a
    rw [Pi.single_eq_same,(central_iff.mp hv).2.1] at h1
    exact hne h1

omit [Fintype J] [DecidableEq J] [CharZero K] in
theorem two_colors (a i : A) (h : a ≠ i) (r : ℕ) :
    ∃ c : A → K, c a = r ∧ ∑ j, c j = ((r+1 : ℕ) : K) := by
  refine ⟨fun j => (if j = a then (r : K) else 0) + if j = i then 1 else 0,?_,?_⟩
  · simp [h]
  · simp [sum_add_distrib]

end PermExit4

