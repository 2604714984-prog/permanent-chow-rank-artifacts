module
public import PermExit4.Move
public import PermExit4.Coordinates
public import PermExit4.Endpoints

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4

variable {K X V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {R : Subalgebra K (X → K)}

/-- A square minor in bases adapted to the subspace at the reference point. -/
theorem dimension_patch (S : X → Submodule K V) (o : X)
    (lift : ∀ v ∈ S o, ∃ f : X → V, Regular R f ∧ f o = v ∧ ∀ x, f x ∈ S x) :
    ∃ p ∈ R, p o ≠ 0 ∧ ∀ x, p x ≠ 0 → finrank K (S o) ≤ finrank K (S x) := by
  let b := finBasis K (S o)
  obtain ⟨l,hl⟩ := (LinearMap.id (R := K) (M := S o)).exists_extend
  choose f hf he hs using fun i => lift _ (b i).property
  let g := fun x => b.constr K (fun i => f i x)
  let T := fun x => l.comp (g x)
  have ho : T o = LinearMap.id := by
    apply b.ext
    intro i
    simp only [T,g,LinearMap.comp_apply,Basis.constr_basis,he]
    exact LinearMap.congr_fun hl (b i)
  have hr (v : S o) : Regular R (fun x => T x v) := by
    apply Regular.map (f := fun x => g x v) _ l
    simp only [g,Basis.constr_apply,Finsupp.sum]
    exact regular_sum _ (f := fun i x => b.repr v i • f i x) fun i _ =>
      Regular.smul (g := fun _ => b.repr v i) (R.algebraMap_mem _) (hf i)
  refine ⟨_,regular_det hr,by simp [ho],fun x hx => ?_⟩
  have hi : Function.Injective (g x) :=
    Function.Injective.of_comp (g := g x) (f := l) ((T x).equivOfDetNeZero hx).injective
  rw [← LinearMap.finrank_range_of_inj hi]
  apply Submodule.finrank_mono
  rintro _ ⟨v,rfl⟩
  simp only [g,Basis.constr_apply,Finsupp.sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hs i x)

variable {J A : Type*} [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  {u : X → J → A → K} {c : A → K} {d : ℕ}

def filtered (u : J → A → K) (c : A → K) (d : ℕ) :=
  (dOne (equation u c)).comp (middle A J K d).subtype

omit [DecidableEq A] in
theorem range_patch (hu : ∀ j a, (fun x => u x j a) ∈ R) (o : X) :
    ∃ p ∈ R, p o ≠ 0 ∧ ∀ x, p x ≠ 0 →
      finrank K (LinearMap.range (filtered (u o) c d)) ≤
        finrank K (LinearMap.range (filtered (u x) c d)) := by
  refine dimension_patch (fun x => LinearMap.range (filtered (u x) c d)) o ?_
  rintro _ ⟨v,rfl⟩
  refine ⟨fun x => filtered (u x) c d v,?_,rfl,fun _ => ⟨v,rfl⟩⟩
  change Regular R (fun x => dOne (equation (u x) c) v.val)
  simp only [dOne_apply]
  exact regular_sum _ (f := fun i x => equation (u x) c i (v.val i))
    fun i _ => regular_eq hu _ _

theorem maximal_rank [CharZero K] [NoZeroDivisors R] (hu : ∀ j a, (fun x => u x j a) ∈ R)
    (o : X) (b : A → Finset J) (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hs : ∀ i, 2*d ≤ (b i).card+1) (ho : equation (u o) c = repeatOps b c) (y : X) :
    finrank K (LinearMap.range (filtered (u y) c d)) ≤
      finrank K (LinearMap.range (filtered (u o) c d)) := by
  let D := fun x => filtered (u x) c d
  have lift (v : middle A J K d) (h : v ∈ LinearMap.ker (D o)) :
      ∃ f : X → middle A J K d, Regular R f ∧ f o = v ∧ ∀ x, f x ∈ LinearMap.ker (D x) := by
    change dOne (equation (u o) c) v.val = 0 at h
    rw [ho] at h
    have he := (exact_long (c := c) hp hs v.val (fun i => v.property i (Set.mem_univ i))
      0 (by rw [h,zero_smul])).2
    rw [← ho] at he
    obtain ⟨f,hf,hv,hg⟩ := boundary_moves hu o he
    exact ⟨fun x => ⟨f x,(hg x).1⟩,regular_subtype hf,Subtype.ext hv,fun x => (hg x).2⟩
  obtain ⟨p,hp',h0,hl⟩ := dimension_patch (fun x => LinearMap.ker (D x)) o lift
  obtain ⟨q,hq,hy,hr⟩ := range_patch (c := c) (d := d) hu y
  obtain ⟨x,h1,h2⟩ := meet_one hp' hq h0 hy
  apply (hr x h2).trans
  have hk := hl x h1
  have ha := (D x).finrank_range_add_finrank_ker
  have hb := (D o).finrank_range_add_finrank_ker
  change finrank K (D x).range ≤ finrank K (D o).range
  omega


theorem rank_and_moments [CharZero K] [NoZeroDivisors R]
    (hu : ∀ j a, (fun x => u x j a) ∈ R)
    (o : X) (b : A → Finset J) (hp : ∀ i j, i ≠ j → Disjoint (b i) (b j))
    (hs : ∀ i, 2*d ≤ (b i).card+1) (ho : equation (u o) c = repeatOps b c) :
    ∃ p ∈ R, p o ≠ 0 ∧ ∀ x, p x ≠ 0 → Moments (u x) c d ∧
      finrank K (LinearMap.range (filtered (u x) c d)) =
        finrank K (LinearMap.range (filtered (u o) c d)) := by
  obtain ⟨p,hp',h0,hm⟩ := move hu o b hp hs ho
  obtain ⟨q,hq,h1,hr⟩ := range_patch (c := c) (d := d) hu o
  exact ⟨p*q,mul_mem hp' hq,mul_ne_zero h0 h1,fun x h =>
    ⟨hm x (left_ne_zero_of_mul h), le_antisymm (maximal_rank hu o b hp hs ho x)
      (hr x (right_ne_zero_of_mul h))⟩⟩

end PermExit4

