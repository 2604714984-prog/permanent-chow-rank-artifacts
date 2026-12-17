module

public import PermR90P5Border.AxisOrder
public import PermR90P5Border.CubicSaturation

/-! Applying ordered-cubic dual saturation to one common-axis graph order. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Axis
open Finset Module IsLocalRing Cubic
variable {F K : Type*} [Field F] [Field K] {T : Table F 5 15} {O : ValuationSubring F}
    {swap : Bool} {a : Fin 5} (G : ∀ i, PlaneGraph T O i (U swap a)) (I : Finset (Fin 15))

theorem cell_mem (swap : Bool) (a j : Fin 5) : cell swap a j ∈ U swap a :=
  mem_image_of_mem _ (mem_univ _)

theorem gen_inside (u v : Cell 5) (hv : v ∈ U swap a) :
    Order.gen (X G I) (u,v) = 0 := by
  apply Subtype.ext
  funext i
  exact (G i.val).inside u v hv

theorem gen_outside (u v : Cell 5) (hu : u ∉ U swap a) :
    Order.gen (X G I) (u,v) = 0 := by
  apply Subtype.ext
  funext i
  exact (G i.val).outside u v hu

theorem bar_axis (j c : Fin 5) : bar G I j (cell swap a c) = if c = j then 1 else 0 := by
  rw [bar,Y,gen_inside G I _ _ (cell_mem _ _ _),add_zero]
  cases swap <;> by_cases h : c = j <;> simp [cell,h]

theorem bar_other (j r c : Fin 5) (hr : r ≠ a) :
    bar G I j (cell swap r c) =
      Order.red (X G I) (Order.gen (X G I) (cell swap a j,cell swap r c)) := by
  have hn : cell swap r c ≠ cell swap a j := by cases swap <;> simp [cell,hr]
  rw [bar,Y,ite_eq_right hn,zero_add]

theorem separated (h : FreeFactors K T) : Order.Separated (X G I) := by
  intro i j hij
  by_contra hn
  apply graph_ne O T i.val _ h (fun e => hij (Subtype.ext e)) (G i.val) (G j.val)
  funext u v
  exact not_not.mp (fun h => hn ⟨(u,v),h⟩)

theorem fiber_dim (h : FreeFactors K T) :
    finrank (ResidueField O) (Order.Fiber (X G I)) = I.card :=
  (Order.fiber_rank _ (separated G I h)).trans (Fintype.card_coe _)

theorem framed : Framed T I (evalFrame O (Order.generated (X G I)) (Y G I)) := by
  apply framed_graph _ _ swap a (fun i => G i.val)
  · intro u hu
    obtain ⟨j,_,hj⟩ := mem_image.mp hu
    exact ⟨j,hj⟩
  · intro i j g
    unfold Y
    split <;> rfl

variable (z : Fin 5 → Order.Fiber (X G I))
    (form : ∀ j r c, bar G I j (cell swap r c) = if c = j then z r else 0)

include form in
theorem form_unit : z a = 1 := by
  have he := form 0 a 0
  rwa [bar_axis,ite_eq_left rfl,ite_eq_left rfl,eq_comm] at he

include form in
theorem form_adjoin :
    Algebra.adjoin (ResidueField O) (Set.range z) = ⊤ := by
  apply top_unique
  rw [← Order.fiber_gen (X G I)]
  apply Algebra.adjoin_le
  rintro _ ⟨⟨u,v⟩,rfl⟩
  change Order.red (X G I) (Order.gen (X G I) (u,v)) ∈ Algebra.adjoin (ResidueField O) (Set.range z)
  by_cases hu : u ∈ U swap a
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    obtain ⟨r,c,rfl⟩ : ∃ r c, cell swap r c = v :=
      ⟨Cubic.row swap v,Cubic.column swap v,by cases swap <;> rfl⟩
    by_cases hr : r = a
    · subst r
      rw [gen_inside G I _ _ (cell_mem _ _ _),map_zero]
      exact zero_mem _
    rw [← bar_other G I _ _ _ hr,form]
    split
    · exact Algebra.subset_adjoin (Set.mem_range_self r)
    · exact zero_mem _
  · rw [gen_outside G I u v hu,map_zero]
    exact zero_mem _

include form in
theorem form_rad (r : Fin 5) (hr : r ≠ a) : z r ∈ Order.rad (X G I) := by
  have he := form 0 r 0
  rw [ite_eq_left rfl,bar_other G I _ _ _ hr] at he
  exact Ideal.subset_span ⟨_,he⟩

variable [CharZero (ResidueField O)]

include form in
theorem form_bound (h : FreeFactors K T) (lt : I.card < 16) (hs : ∀ r, r ≠ a → z r ^ 2 = 0) :
    hits T O 3 I ≤ 10 * (I.card - finrank (ResidueField O) (smallSpan (ResidueField O) z)) :=
  hits_le T O I (Order.generated (X G I)) (Order.red _) (Order.red_ground _)
    (Y G I) swap a z (fiber_dim G I h) lt (framed G I)
    ⟨form_unit G I z form,hs,form_adjoin G I z form⟩ form

theorem regular_five (h : FreeFactors K T) (hi : I.card = 5) (hr : Regular G I) :
    hits T O 3 I ≤ 10 := by
  obtain ⟨z,hz,hs⟩ := hr
  have hu : Cubic.Uniform (ResidueField O) a z :=
    ⟨form_unit G I z hz,hs,form_adjoin G I z hz⟩
  have hd := (fiber_dim G I h).trans hi
  have : Nontrivial (Order.Fiber (X G I)) := nontrivial_of_finrank_eq_succ hd
  have h₁ := hu.four_low hd
  have h₂ := form_bound G I z hz h (by omega) hs
  omega

theorem ten_hits_le (h : FreeFactors K T) (hi : I.card = 10) (hr : Regular G I) :
    hits T O 3 I ≤ 50 := by
  obtain ⟨z,hz,hs⟩ := hr
  have hu : Cubic.Uniform (ResidueField O) a z :=
    ⟨form_unit G I z hz,hs,form_adjoin G I z hz⟩
  have hd := (fiber_dim G I h).trans hi
  have : Nontrivial (Order.Fiber (X G I)) := nontrivial_of_finrank_eq_succ hd
  have h₁ := hu.five_low hd
  have h₂ := form_bound G I z hz h (by omega) hs
  omega

include form in
theorem four_zero (h : FreeFactors K T) (hi : I.card = 4) (hs : ∀ r, r ≠ a → z r ^ 2 = 0)
    (hk : ∀ i j, i ≠ a → j ≠ a → z i * z j = 0) : hits T O 3 I = 0 := by
  have hu : Cubic.Uniform (ResidueField O) a z :=
    ⟨form_unit G I z form,hs,form_adjoin G I z form⟩
  have h₁ := form_bound G I z form h (by omega) hs
  rw [hu.all_low hk,finrank_top,fiber_dim G I h,Nat.sub_self,mul_zero] at h₁
  exact Nat.eq_zero_of_le_zero h₁

end PermR90P5Border.Bridge.Axis

