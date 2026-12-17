module
public import PermAllN.Wave93B.Basics

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {x y : V K n} {a b : ℕ}

theorem Homog.prod (hx : Homog a x) (hy : Homog b y) : Homog (a+b) (x ⋄ y) := by
  intro S h
  rw [sqMul_apply] at h
  obtain ⟨T,hT,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hh := (mem_powerset.mp hT)
  have := hx _ (left_ne_zero_of_mul he)
  have hv := hy _ (right_ne_zero_of_mul he)
  have := card_le_card hh
  rw [card_sdiff_of_subset hh] at hv
  omega

abbrev z (K : Type*) [Field K] (i : Fin n) := unit K {i}
theorem z_hom (i : Fin n) : Homog 1 (z K i) := by
  intro S h
  by_cases e : S = {i}
  · simp [e]
  simp [z,unit,e] at h

theorem hom1_of_offset {u : V K n} {c : K} (h : u = z K i + c • z K t) : Homog 1 u := by
  intro S hs
  by_contra h'
  have a : z K i S = 0 := Classical.byContradiction fun e => h' (z_hom i S e)
  have b : z K t S = 0 := by_contra fun e => h' (z_hom t S e)
  simp [h,a,b] at hs

theorem supported_face (ha : 0 < a) (ht : t ∉ B) (h : Supported t B a x) {S} (he : x S ≠ 0) :
    S.card=a ∧ t ∈ S ∧ S.erase t ⊆ B := by
  obtain ⟨U,hU,rfl⟩ := mem_image.mp (h _ he)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hU
  have ht' : t ∉ U := fun h => ht (hs h)
  exact ⟨by rw [card_insert_of_notMem ht',hc];omega,mem_insert_self ..,by rwa [erase_insert ht']⟩

theorem free_pair (_ht : t ∉ B) (h : Supported t B 2 x) {S} (he : x S ≠ 0) :
    ∃ i ∈ B, S={t,i} := by
  obtain ⟨U,hU,rfl⟩ := mem_image.mp (h _ he)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hU
  obtain ⟨j,rfl⟩ := card_eq_one.mp hc
  exact ⟨j,hs (mem_singleton_self _),rfl⟩

theorem square_zero (ht : t ∉ B) (h : Supported t B 2 x) :
    x ⋄ z K t = 0 := by
  rw [sqMul_comm]
  funext S
  rw [sqMul_unit_apply]
  split
  · exact by_contra fun e => ((mem_sdiff.mp (supported_face (by decide) ht h e).2.1).2 (mem_singleton_self _))
  rfl

theorem prod_free (ht : t ∉ B) (h : Supported t B 2 x)
    {S : Face n} (hs : S ⊆ B) (hc : S.card=a) :
    Supported t B (a+2) (x ⋄ unit K S) := by
  rw [sqMul_comm]
  intro T he
  rw [sqMul_unit_apply] at he
  split at he
  · rename_i hst
    obtain ⟨i,hi,eq⟩ := free_pair ht h he
    have hne : i ∉ S := (mem_sdiff.mp (show i ∈ T \ S by simp [eq])).2
    refine mem_image.mpr ⟨insert i S,mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hi,hs⟩,by rw [card_insert_of_notMem hne,hc];omega⟩,?_⟩
    have := sdiff_union_of_subset hst
    rw [eq] at this
    simpa using this
  contradiction

theorem pure_sub (h : Supported t B a x) (g : Supported t B a y) : Supported t B a (x-y) := by
  intro S he
  by_contra e
  have hx : x S = 0 := by_contra fun a => e (h _ a)
  have hy : y S = 0 := by_contra fun a => e (g _ a)
  simp [hx,hy] at he

theorem diag {α : Type*} [Fintype α] {U : Submodule K (V K n)}
    (v : α → V K n) (hv : ∀ i, v i ∈ U) (f : α → Face n)
    (hn : ∀ i, v i (f i) ≠ 0) (hz : ∀ i j, i ≠ j → v i (f j) = 0) :
    Fintype.card α ≤ finrank K U := by
  have h := Six.triangular (fun i => (⟨v i,hv i⟩ : U))
    (LinearMap.id : U →ₗ[K] U) (fun i => (LinearMap.proj (f i)).domRestrict U) (fun _ => 0)
    (fun x hx i => by rw [show x = 0 from hx,map_zero]) hn
    (fun i j h => .inl (by_contra fun e => h (hz _ _ (Ne.symm e))))
  exact h.trans (finrank_range_le _)


theorem multiple_rank {R : Face n} {U : Submodule K (V K n)}
    (ht : t ∉ R) (hi : i ∉ R) (he : x {t,i} ≠ 0)
    (hv : ∀ S ∈ R.powersetCard a, ∃ v ∈ U,
      ∀ T ∈ R.powersetCard a, v (T ∪ {t,i}) = (x ⋄ unit K S) (T ∪ {t,i})) :
    R.card.choose a ≤ finrank K U := by
  choose v h g using fun S : R.powersetCard a => hv S S.property
  rw [← card_powersetCard,← Fintype.card_coe]
  have hd (S : R.powersetCard a) : Disjoint S.val {t,i} := by
    have hs := (mem_powersetCard.mp S.property).1
    rw [disjoint_left]
    intro y hy h
    rcases mem_insert.mp h with rfl|h
    · exact ht (hs hy)
    obtain rfl := mem_singleton.mp h
    exact hi (hs hy)
  apply diag v h (fun S => S.val ∪ {t,i})
  · intro S
    rw [g S _ S.property,sqMul_comm,sqMul_unit_apply,ite_eq_left subset_union_left,
      union_sdiff_cancel_left (hd S)]
    exact he
  intro S T hst
  rw [g S _ T.property,sqMul_comm,sqMul_unit_apply]
  refine ite_eq_right (fun he => hst (Subtype.ext (eq_of_subset_of_card_le ?_ ?_)))
  · intro y hy
    exact (mem_union.mp (he hy)).resolve_right (disjoint_left.mp (hd S) hy)
  rw [(mem_powersetCard.mp T.property).2,(mem_powersetCard.mp S.property).2]

theorem offset_prod {u : V K n} {c : K} (ht : t ∉ B) (hx : Supported t B 2 x)
    (hu : u = z K i + c • z K t) : x ⋄ u = x ⋄ z K i := by
  rw [hu,map_add,map_smul,square_zero ht hx,smul_zero,add_zero]

theorem supported_zero (ht : t ∉ B) (h : Supported t B 2 x)
    (hz : ∀ i ∈ B, x {t,i} = 0) : x=0 := by
  funext S
  by_contra e
  obtain ⟨i,hi,rfl⟩ := free_pair ht h e
  exact e (hz i hi)

end Star

end PermAllN.Wave93B

