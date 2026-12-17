module
public import PermAllN.Statement

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

abbrev J (K : Type*) [Field K] (n j : ℕ) := ker (Board.polar K n j)
abbrev W (L : I → Parent K n) (j : ℕ) := LinearMap.range (joint L j)
abbrev M (L : I → Parent K n) (j : ℕ) :=
  LinearMap.range ((joint L j).domRestrict (J K n j))

def read (P : Parent K n) (j : ℕ) : Op K n j →ₗ[K] Layer K (Fin n) j where
  toFun D S := slotMap P D.val S.val
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

abbrev X (P : Parent K n) (j : ℕ) := LinearMap.range (read P j)
abbrev Y (P : Parent K n) := LinearMap.range ((read P 2).domRestrict (J K n 2))
def y (P : Parent K n) := finrank K (Y P)
def Live {m : ℕ} (T : Table K n m) (i : Fin m) := T.w i ≠ 0 ∧ ∀ b, T.L i b ≠ 0

theorem y_cap (P : Parent K n) : y P ≤ n.choose 2 :=
  (Y P).finrank_le.trans_eq (layer_finrank K n 2)

theorem embed_read (P : Parent K n) {j} (D : Op K n j) :
    embedLayer (read P j D) = slotMap P D.val :=
  embed_joint (fun _ : Unit => P) D ()

theorem root_le (L : I → Parent K n) (j : ℕ) : M L j ≤ W L j := by
  rintro _ ⟨D,rfl⟩
  exact ⟨D.val,rfl⟩

theorem sends (L : I → Parent K n) (q : J K n 2) (j : ℕ) :
    (W L j).map (jointStep L q.val j) ≤ M L (j+2) := by
  rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
  have hq : act q.val.val (target K n).val = 0 := q.property
  refine ⟨⟨mulOp D q.val,?_⟩,(jointStep_mul L q.val D).symm⟩
  change act (D.val * q.val.val) (target K n).val = 0
  rw [act_mul,hq,map_zero]

section Slices
variable {V : Type*} [AddCommGroup V] [Module K V]

def killed (U : Submodule K (I → V)) (s : Finset I) : Submodule K (I → V) where
  carrier := {x | x ∈ U ∧ ∀ i ∈ s, x i = 0}
  zero_mem' := ⟨U.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun {_ _} h g => ⟨U.add_mem h.1 g.1,fun i hi => by simp [h.2 i hi,g.2 i hi]⟩
  smul_mem' := fun a _ h => ⟨U.smul_mem a h.1,fun i hi => by simp [h.2 i hi]⟩

def slice (U : Submodule K (I → V)) (s : Finset I) (i : I) :=
  (killed U s).map (LinearMap.proj i)

variable [Fintype I] [FiniteDimensional K V]

theorem split_slice [DecidableEq I] (U : Submodule K (I → V)) (s : Finset I) (i : I) :
    finrank K (slice U s i) + finrank K (killed U (insert i s)) = finrank K (killed U s) := by
  have h : killed U (insert i s) = killed U s ⊓ ker (LinearMap.proj i) := by
    ext x
    change (_ ∧ ∀ a ∈ insert i s, x a = 0) ↔ (_ ∧ ∀ a ∈ s, x a = 0) ∧ x i = 0
    simp only [forall_mem_insert]; tauto
  rw [h,slice,← range_domRestrict]
  exact restrict_rank _ _

theorem slice_sum [LinearOrder I] (U : Submodule K (I → V)) :
    ∑ i, finrank K (slice U (univ.filter (· < i)) i) = finrank K U := by
  classical
  suffices h : ∀ s : Finset I, (∑ i ∈ s, finrank K (slice U (s.filter (· < i)) i)) +
      finrank K (killed U s) = finrank K U by
    have e : killed U univ = ⊥ := by
      rw [eq_bot_iff]
      exact fun x hx => show x = 0 from funext fun i => hx.2 i (mem_univ _)
    have r := h univ
    rw [e,finrank_bot,add_zero] at r
    exact r
  intro s
  induction s using Finset.induction_on_max with
  | empty =>
    have e : killed U ∅ = U := by ext; simp [killed]
    rw [e,sum_empty,zero_add]
  | @insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    rw [sum_insert hn,filter_insert,ite_eq_right (lt_irrefl a),filter_true_of_mem ha]
    have he : (∑ i ∈ s, finrank K (slice U ((insert a s).filter (· < i)) i)) =
        ∑ i ∈ s, finrank K (slice U (s.filter (· < i)) i) := by
      apply sum_congr rfl
      intro i hi
      rw [filter_insert,ite_eq_right (not_lt.mpr (ha i hi).le)]
    rw [he,add_comm _ (∑ i ∈ s, _),add_assoc,split_slice]
    exact ih
end Slices

theorem slice_actual (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ) :
    slice (M L j) s i ≤ slice (W L j) s i ∧ slice (W L j) s i ≤ X (L i) j := by
  constructor
  · exact Submodule.map_mono (fun _ hx => ⟨root_le L j hx.1,hx.2⟩)
  · rintro _ ⟨v,hv,rfl⟩
    obtain ⟨D,rfl⟩ := hv.1
    exact ⟨D,rfl⟩

theorem lift_slice (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ)
    {v u} (hv : v ∈ slice (W L j) s i) (hu : u ∈ Y (L i)) :
    layerMul v u ∈ slice (M L (j+2)) s i := by
  obtain ⟨x,hx,rfl⟩ := hv
  obtain ⟨q,rfl⟩ := hu
  refine ⟨jointStep L q.val j x,⟨sends L q j ⟨x,hx.1,rfl⟩,?_⟩,?_⟩
  · intro a ha
    change stepMap _ j (x a) = 0
    rw [hx.2 a ha,map_zero]
  · apply embedLayer_injective
    change embedLayer (stepMap _ j (x i)) = embedLayer (layerMul (x i) (read (L i) 2 q.val))
    rw [step_embed _ (slotMap_support (L i) q.val),embedLayer_layerMul,embed_read,sqMul_comm]

theorem slice_increase (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ)
    (q : J K n 2) (g : Good (slotMap (L i) q.val.val)) (hj : 2*j+2 ≤ n) :
    finrank K (slice (W L j) s i) ≤ finrank K (slice (M L (j+2)) s i) := by
  let f := stepMap (slotMap (L i) q.val.val) j
  have h : (slice (W L j) s i).map f ≤ slice (M L (j+2)) s i := by
    rintro _ ⟨v,hv,rfl⟩
    have he : f v = layerMul v (read (L i) 2 q.val) := by
      apply embedLayer_injective
      rw [step_embed _ (slotMap_support (L i) q.val),embedLayer_layerMul,embed_read,sqMul_comm]
    rw [he]
    exact lift_slice L s i j hv ⟨q,rfl⟩
  have he := Submodule.finrank_mono h
  have hi : Function.Injective (f.domRestrict (slice (W L j) s i)) :=
    fun _ _ eq => Subtype.ext (g.inj (slotMap_support (L i) q.val) j hj eq)
  rw [← range_domRestrict,finrank_range_of_inj hi] at he
  exact he

end PermAllN.Wave93
