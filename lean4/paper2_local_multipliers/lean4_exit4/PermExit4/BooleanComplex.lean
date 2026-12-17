module
public import PermExit4.Short

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {J K : Type*} [Field K] [Fintype J] [DecidableEq J]
  {B C S : Finset J} {d k : ℕ}
variable {A : Type*} {s : Finset A} {b : A → Finset J} {c : A → K}
  {x : Words J K}
variable [DecidableEq A] [Fintype A]

def equation (u : J → A → K) (c : A → K) (a : A) : Module.End K (Words J K) :=
  (∑ j, u j a • pick j) - c a • LinearMap.id

omit [Fintype A] [DecidableEq A] in
theorem eq_apply (u : J → A → K) (a : A) (x : Words J K) :
    equation u c a x = (∑ j, u j a • pick j x) - c a • x := by
  simp [equation, LinearMap.sum_apply]

omit [Fintype A] [DecidableEq A] in
theorem eq_low (u : J → A → K) (a : A) (hx : x ∈ low J K d) :
    equation u c a x ∈ low J K (d+1) := by
  rw [eq_apply]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ =>
    Submodule.smul_mem _ _ (pick_low _ hx)) (Submodule.smul_mem _ _
    (show x ∈ low J K (d+1) from fun S hs => hx S (by omega)))

omit [Fintype A] [DecidableEq A] in
theorem eq_comm (u : J → A → K) (a i : A) (x : Words J K) :
    equation u c a (equation u c i x) = equation u c i (equation u c a x) := by
  have he (j : J) : pick j (equation u c i x) = equation u c i (pick j x) := by
    simp only [eq_apply, map_sub, map_sum, map_smul, pick_comm j]
  rw [eq_apply u a, eq_apply u a x, map_sub, map_sum, map_smul]
  simp only [he,map_smul]

abbrev Ops (A J K : Type*) [Field K] := A → Module.End K (Words J K)

def dOne (f : Ops A J K) : (A → Words J K) →ₗ[K] Words J K :=
  ∑ a, (f a).comp (LinearMap.proj a)

omit [Fintype J] [DecidableEq J] [DecidableEq A] in
theorem dOne_apply (f : Ops A J K) (g : A → Words J K) :
    dOne f g = ∑ i, f i (g i) := by simp [dOne, LinearMap.sum_apply]

/-- A generator with orientation chosen by the ordered pair. -/
def pairRel (f : Ops A J K) (i j : A) (x : Words J K) : A → Words J K :=
  Pi.single i (f j x) - Pi.single j (f i x)

omit [Fintype J] [DecidableEq J] in
theorem dOne_single (f : Ops A J K) (a : A) (x : Words J K) :
    dOne f (Pi.single a x) = f a x := by
  rw [dOne_apply, sum_eq_single a]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

def boundaries (f : Ops A J K) (d : ℕ) :=
  Submodule.span K {g | ∃ i j x, x ∈ low J K (d-1) ∧ pairRel f i j x = g}

theorem dOne_dTwo (u : J → A → K) :
    boundaries (equation u c) d ≤ LinearMap.ker (dOne (equation u c)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,x,_,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, pairRel, map_sub, dOne_single, dOne_single,
    eq_comm u j i, sub_self]

def repeatOps (b : A → Finset J) (c : A → K) : Ops A J K :=
  fun a => block (b a) (c a)

omit [Fintype A] [DecidableEq A] in
theorem block_low (B : Finset J) (a : K) (hx : x ∈ low J K d) :
    block B a x ∈ low J K (d+1) := by
  simp only [block, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun _ _ => pick_low _ hx)
    (Submodule.smul_mem _ _ (show x ∈ low J K (d+1) from fun S hs => hx S (by omega)))

omit [Fintype A] [DecidableEq A] in
theorem block_comm (B C : Finset J) (a a' : K) (x : Words J K) :
    block B a (block C a' x) = block C a' (block B a x) :=
  comm_block _ (fun j _ y => (comm_block _ (fun i _ => pick_comm j i) y).symm) x

/- Elimination modulo all pair boundaries, with a slot for exceptional cycles. -/
omit [Fintype A] in
theorem eliminate (H : Submodule K (A → Words J K))
    (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hb : boundaries (repeatOps b c) d ≤ H)
    (hd : ∀ (a : A) (t : Finset A), a ∉ t → ∀ y ∈ low J K d,
      (∀ k, level (b a) (k+1) (block (b a) (c a) y) ∈ other b c t d) →
      ∃ v ∈ low J K d, block (b a) (c a) v = 0 ∧ Pi.single a v ∈ H ∧
        y-v ∈ other b c t (d-1))
    (g : A → Words J K) (hg : ∀ i ∈ s, g i ∈ low J K d)
    (t : K) (he : ∑ i ∈ s, block (b i) (c i) (g i) = t • z K ∅) :
    t = 0 ∧ ∑ i ∈ s, Pi.single i (g i) ∈ H := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have h := congrFun he ∅
    simp [z] at h
    simp [h]
  | @insert a s ha ih =>
    rw [sum_insert ha] at he ⊢
    have hlevel (k : ℕ) : level (b a) (k+1) (block (b a) (c a) (g a)) ∈ other b c s d := by
      rw [eq_sub_of_add_eq he, map_sub, map_smul, level_z]
      simp only [inter_empty, card_empty, Nat.zero_ne_add_one, ite_false, smul_zero, zero_sub]
      apply Submodule.neg_mem
      exact other_level (fun i hi => hp a i (by rintro rfl; contradiction)) (k+1) ⟨g, fun i hi => hg i (mem_insert_of_mem hi),rfl⟩
    obtain ⟨v,_,hv,hvh,q,hq,hqe⟩ := hd a s ha (g a) (hg a (mem_insert_self _ _)) hlevel
    let g' := fun i => g i + block (b a) (c a) (q i)
    have hg' (i) (hi : i ∈ s) : g' i ∈ low J K d := by
      refine Submodule.add_mem _ (hg i (mem_insert_of_mem hi)) ?_
      by_cases h : d = 0
      · have h0 : q i = 0 := funext fun S => hq i hi S (by omega)
        simp [h0]
      have h1 := block_low (b a) (c a) (hq i hi)
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h1
    have he' : ∑ i ∈ s, block (b i) (c i) (g' i) = t • z K ∅ := by
      simp only [g', map_add, sum_add_distrib]
      rw [sum_congr (s₂ := s) rfl (fun i _ => block_comm (b i) (b a) (c i) (c a) (q i)),
        ← map_sum, hqe, map_sub, hv, sub_zero, add_comm, he]
    obtain ⟨ht,hg''⟩ := ih g' hg' he'
    refine ⟨ht,?_⟩
    have hs : ∑ i ∈ s, pairRel (repeatOps b c) a i (q i) ∈ H :=
      Submodule.sum_mem _ fun i hi => hb (Submodule.subset_span ⟨a,i,q i,hq i hi,rfl⟩)
    have e : Pi.single a (g a) + ∑ i ∈ s, Pi.single i (g i) =
        Pi.single a v + ∑ i ∈ s, pairRel (repeatOps b c) a i (q i) +
          ∑ i ∈ s, Pi.single i (g' i) := by
      simp only [pairRel, repeatOps, g', Pi.single_add, sum_sub_distrib, sum_add_distrib]
      have eq := congrArg (LinearMap.single K (fun _ : A => Words J K) a) hqe
      rw [map_sum, map_sub] at eq
      simp only [LinearMap.single_apply] at eq
      rw [eq]
      abel
    rw [e]
    exact H.add_mem (H.add_mem hvh hs) hg''


omit [Fintype J] [DecidableEq J] in
theorem sum_single (g : A → Words J K) : ∑ i, Pi.single i (g i) = g := by
  funext i
  simp [Pi.single_apply]

variable [CharZero K]

theorem exact_long (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hs : ∀ i, 2*d ≤ (b i).card+1)
    (g : A → Words J K) (hg : ∀ i, g i ∈ low J K d)
    (t : K) (he : dOne (repeatOps b c) g = t • z K ∅) :
    t = 0 ∧ g ∈ boundaries (repeatOps b c) d := by
  rw [dOne_apply] at he
  rw [← sum_single g]
  refine eliminate _ hp le_rfl ?_ g (fun i _ => hg i) t he
  intro a s ha y hy h
  refine ⟨0, Submodule.zero_mem _, map_zero _, by simp, ?_⟩
  rw [sub_zero]
  exact divide_long (fun i hi => hp a i (by rintro rfl; contradiction)) (hs a) hy h

def central (B : Finset J) (a : K) (r : ℕ) : Submodule K (Words J K) :=
  low J K (r+1) ⊓ LinearMap.ker (level B r - LinearMap.id) ⊓
    LinearMap.ker (up B) ⊓ LinearMap.ker (((r : K)-a) • LinearMap.id)

def centers (b : A → Finset J) (c : A → K) (r : ℕ) : Submodule K (A → Words J K) :=
  Submodule.pi Set.univ fun i => central (b i) (c i) r

omit [CharZero K] [Fintype A] [DecidableEq A] in
theorem central_iff {a : K} : x ∈ central B a k ↔ x ∈ low J K (k+1) ∧
    level B k x = x ∧ up B x = 0 ∧ ((k : K)-a) • x = 0 := by
  simp [central, sub_eq_zero, and_assoc]

omit [CharZero K] [Fintype A] [DecidableEq A] in
theorem central_cycle {a : K} (h : x ∈ central B a k) : block B a x = 0 := by
  obtain ⟨_,he,hu,hs⟩ := central_iff.mp h
  simpa only [he,hu,hs,zero_add] using block_level B a k x

omit [CharZero K] [Fintype A] in
theorem boundary_level (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    {g : A → Words J K} (h : g ∈ boundaries (repeatOps b c) (k+1)) (a : A) :
    level (b a) k (g a) = 0 := by
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,y,hy,rfl⟩ := hw
    rw [Nat.add_sub_cancel] at hy
    by_cases hi : a = i <;> by_cases hj : a = j
    · subst i j; simp [pairRel]
    · subst i
      simp [pairRel, hj, repeatOps, level_comm (hp a j hj), high_zero (b a) hy le_rfl]
    · subst j
      simp [pairRel, hi, repeatOps, level_comm (hp a i hi), high_zero (b a) hy le_rfl]
    · simp [pairRel, hi,hj]
  | _ => simp_all

/-- Every short cycle has a unique representative in the direct product of central kernels. -/
theorem short_normal_form (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hk : 0 < k) (hs : ∀ i, 2*k = (b i).card)
    (g : A → Words J K) (hg : ∀ i, g i ∈ low J K (k+1))
    (he : dOne (repeatOps b c) g = 0) :
    ∃! v, v ∈ centers b c k ∧ g-v ∈ boundaries (repeatOps b c) (k+1) := by
  let H := boundaries (repeatOps b c) (k+1) ⊔ centers b c k
  have hm : g ∈ H := by
    rw [← sum_single g]
    refine (eliminate H hp le_sup_left ?_ g (fun i _ => hg i) 0 ?_).2
    · intro a s ha y hy h
      obtain ⟨hu,hc,ho⟩ := divide_short hk (hs a)
        (fun i hi => hp a i (by rintro rfl; contradiction))
        (fun i _ => by rw [← hs]; omega) hp hy h
      have hv := level_low (b a) k hy
      have hz := central_iff.mpr ⟨hv,level_idem _ _ _,hu,hc⟩
      refine ⟨_, hv, central_cycle hz, ?_, ho⟩
      apply (show centers b c k ≤ H from le_sup_right)
      intro i _
      by_cases hi : i = a
      · subst i; simpa
      · simp [hi]
    · rw [zero_smul, ← he, dOne_apply]; rfl
  obtain ⟨w,hw,v,hv,hg'⟩ := Submodule.mem_sup.mp hm
  refine ⟨v,⟨hv,by rwa [← hg', add_sub_cancel_right]⟩,?_⟩
  rintro v' ⟨hv',hg''⟩
  funext i
  have h := boundary_level hp hg'' i
  rw [Pi.sub_apply,map_sub,(central_iff.mp (hv' i (Set.mem_univ i))).2.1, ← hg',
    Pi.add_apply,map_add,boundary_level hp hw,(central_iff.mp (hv i (Set.mem_univ i))).2.1,
    zero_add, sub_eq_zero] at h
  exact h.symm

end PermExit4

