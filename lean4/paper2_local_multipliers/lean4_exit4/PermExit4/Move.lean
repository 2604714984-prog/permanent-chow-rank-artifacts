module
public import PermExit4.BooleanComplex
public import PermExit4.Stability

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {X J K A : Type*} [Field K] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  {R : Subalgebra K (X → K)} {u : X → J → A → K} {c : A → K} {d : ℕ}

def middle (A J K : Type*) [Field K] (d : ℕ) : Submodule K (A → Words J K) :=
  Submodule.pi Set.univ fun _ => low J K d

def aug (f : Ops A J K) (d : ℕ) :
    (middle A J K d × K) →ₗ[K] Words J K :=
  ((dOne f).comp (middle A J K d).subtype).coprod (LinearMap.toSpanSingleton K _ (z K ∅))

omit [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A] in
theorem regular_subtype {V : Type*} [AddCommGroup V] [Module K V]
    {S : Submodule K V} {f : X → S} (h : Regular R (fun x => (f x : V))) :
    Regular R f := by
  intro l
  obtain ⟨l',hl⟩ := l.exists_extend
  rw [← hl]
  exact h l'

omit [Fintype A] [DecidableEq A] in
theorem regular_eq (hu : ∀ j a, (fun x => u x j a) ∈ R) (a : A) (w : Words J K) :
    Regular R (fun x => equation (u x) c a w) := by
  simp only [eq_apply]
  exact (regular_sum _ (f := fun j x => u x j a • pick j w)
    fun j _ => Regular.smul (hu j a) (regular_const _)).sub (regular_const _)

omit [DecidableEq A] in
theorem regular_aug (hu : ∀ j a, (fun x => u x j a) ∈ R)
    (w : middle A J K d × K) :
    Regular R (fun x => aug (equation (u x) c) d w) := by
  change Regular R (fun x => dOne (equation (u x) c) w.1.val + w.2 • z K ∅)
  simp only [dOne_apply]
  exact (regular_sum _ (f := fun i x => equation (u x) c i (w.1.val i))
    fun i _ => regular_eq hu _ _).add (regular_const _)

theorem boundary_moves (hu : ∀ j a, (fun x => u x j a) ∈ R) (o : X)
    {g : A → Words J K} (hg : g ∈ boundaries (equation (u o) c) d) :
    ∃ f : X → A → Words J K, Regular R f ∧ f o = g ∧
      ∀ x, f x ∈ middle A J K d ∧ dOne (equation (u x) c) (f x) = 0 := by
  induction hg using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,j,v,hv,rfl⟩ := hw
    refine ⟨fun x => pairRel (equation (u x) c) i j v, ?_, rfl, fun x => ⟨?_,?_⟩⟩
    · exact ((regular_eq (c := c) hu j v).map (LinearMap.single K (fun _ : A => Words J K) i)).sub
        ((regular_eq (c := c) hu i v).map (LinearMap.single K (fun _ : A => Words J K) j))
    · intro a _
      have h (i j : A) : (Pi.single i (equation (u x) c j v) : A → Words J K) a ∈ low J K d := by
        rw [Pi.single_apply]
        split
        · by_cases hd : d = 0
          · have e : v = 0 := funext fun S => hv S (by omega)
            simp [e]
          have hl := eq_low (c := c) (u x) j hv
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ d)] at hl
        · simp
      exact Submodule.sub_mem _ (h i j) (h j i)
    · exact dOne_dTwo (d := d) (c := c) (u x) (Submodule.subset_span ⟨i,j,v,hv,rfl⟩)
  | zero => exact ⟨fun _ => 0, regular_const _,rfl, fun x => ⟨Submodule.zero_mem _,map_zero _⟩⟩
  | add a b _ _ ih ih' =>
    obtain ⟨f,hf,rfl,h⟩ := ih
    obtain ⟨g,hg,rfl,h'⟩ := ih'
    exact ⟨_, hf.add hg, rfl, fun x => ⟨Submodule.add_mem _ (h x).1 (h' x).1,
      by rw [map_add,(h x).2,(h' x).2,add_zero]⟩⟩
  | smul r a _ ih =>
    obtain ⟨f,hf,rfl,h⟩ := ih
    exact ⟨_, Regular.smul (g := fun _ => r) (R.algebraMap_mem r) hf, rfl,
      fun x => ⟨Submodule.smul_mem _ _ (h x).1, by rw [map_smul,(h x).2,smul_zero]⟩⟩

def Moments (u : J → A → K) (c : A → K) (d : ℕ) :=
  ∃ L : Words J K →ₗ[K] K, L (z K ∅) = 1 ∧
    ∀ a (S : Finset J), S.card < d → L (equation u c a (z K S)) = 0

theorem move [CharZero K] (hu : ∀ j a, (fun x => u x j a) ∈ R)
    (o : X) (b : A → Finset J) (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hs : ∀ i, 2*d ≤ (b i).card+1)
    (ho : equation (u o) c = repeatOps b c) :
    ∃ p ∈ R, p o ≠ 0 ∧ ∀ x, p x ≠ 0 → Moments (u x) c d := by
  let D := fun x => aug (equation (u x) c) d
  let t := LinearMap.snd K (middle A J K d) K
  have lift (w : middle A J K d × K) (hw : D o w = 0) :
      ∃ f : X → middle A J K d × K, Regular R f ∧ f o = w ∧
        ∀ x, D x (f x) = 0 ∧ t (f x) = 0 := by
    change dOne (equation (u o) c) w.1.val + w.2 • z K ∅ = 0 at hw
    rw [ho, add_eq_zero_iff_eq_neg, ← neg_smul] at hw
    obtain ⟨ht,hg⟩ := exact_long hp hs w.1.val (fun i => w.1.property i (Set.mem_univ i)) _ hw
    rw [← ho] at hg
    obtain ⟨f,hf,he,h⟩ := boundary_moves hu o hg
    let F := fun x => (⟨f x, (h x).1⟩ : middle A J K d)
    have hr : Regular R F := regular_subtype hf
    exact ⟨_, hr.map (LinearMap.inl K _ K),Prod.ext (Subtype.ext he) (neg_eq_zero.mp ht).symm,
      fun x => ⟨by change dOne _ (f x) + (0 : K) • z K ∅ = 0; rw [(h x).2,zero_smul,add_zero],rfl⟩⟩
  obtain ⟨p,pr,p0,h⟩ := stable_kernel D t o (regular_aug hu) lift
  refine ⟨p,pr,p0,fun x hx => ?_⟩
  let f := (dOne (equation (u x) c)).comp (middle A J K d).subtype
  have hn : z K ∅ ∉ LinearMap.range f := by
    rintro ⟨v,hv⟩
    have ht := h x hx (v,-1) (by change f v + (-1 : K) • z K ∅ = 0; simp [hv])
    exact neg_ne_zero.mpr one_ne_zero ht
  obtain ⟨L,hL,hz⟩ := separator hn
  refine ⟨L,hL,fun a S hS => hz _ ?_⟩
  have hlow : Pi.single a (z K S) ∈ middle A J K d := by
    intro i _
    rw [Pi.single_apply]
    split
    · exact low_z hS
    · simp
  exact ⟨⟨_,hlow⟩,dOne_single _ _ _⟩

end PermExit4

