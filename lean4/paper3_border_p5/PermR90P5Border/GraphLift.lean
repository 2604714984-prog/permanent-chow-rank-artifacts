module

public import PermR90P5Border.PlaneGraph

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Module LinearMap IsLocalRing
variable {F : Type*} [Field F] {α : Type*} [DecidableEq α] (O : ValuationSubring F)

theorem lift_pivot (E : Submodule F (α → F)) (i : α)
    (h : Pi.single i 1 ∈ special O (residue O) residue_surjective E) :
    ∃ w : α → O, (fun a => (w a : F)) ∈ E ∧ w i = 1 ∧ ∀ j, j ≠ i → residue O (w j) = 0 := by
  obtain ⟨v, hv, he⟩ := h
  have hi : residue O (v i) = 1 := by simpa using congrFun he i
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp ((residue_ne_zero_iff_isUnit _).mp
    (hi.trans_ne one_ne_zero))
  refine ⟨fun a => c * v a, E.smul_mem (c : F) hv, (mul_comm _ _).trans hc, fun j hj => ?_⟩
  have hh : residue O (v j) = 0 := by simpa [Pi.single_apply,hj] using congrFun he j
  rw [map_mul, hh, mul_zero]

/-- Exact elimination over O on a subset of special coordinate directions. -/
theorem lift_column (i : α) (s : Finset α) (hi : i ∉ s)
    (E : Submodule F (α → F))
    (h : ∀ j ∈ insert i s, Pi.single j 1 ∈ special O (residue O) residue_surjective E) :
    ∃ w : α → O, (fun a => (w a : F)) ∈ E ∧ w i = 1 ∧
      (∀ j, j ≠ i → residue O (w j) = 0) ∧ ∀ j ∈ s, w j = 0 := by
  induction s using Finset.induction_on generalizing E with
  | empty =>
    obtain ⟨w, hw, h1, hz⟩ := lift_pivot O E i (h i (by simp))
    exact ⟨w, hw, h1, hz, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨u, hu, he, _⟩ := lift_pivot O E a (h a (by simp))
    have hh : ∀ j ∈ insert i s, Pi.single j 1 ∈
        special O (residue O) residue_surjective (E ⊓ ker (LinearMap.proj a)) := by
      intro j hj
      rw [special_drop O (residue O) residue_surjective E a hu he]
      have hne : a ≠ j := by
        intro ht
        subst j
        simp only [mem_insert] at hj hi
        grind
      refine ⟨h j (by simp only [mem_insert] at hj ⊢; tauto), mem_ker.mpr ?_⟩
      change (Pi.single j 1 : α → ResidueField O) a = 0
      simp [hne]
    obtain ⟨w, ⟨hw, hk⟩, h1, hz, hs⟩ := ih (fun h' => hi (mem_insert_of_mem h')) _ hh
    refine ⟨w, hw, h1, hz, fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact Subtype.ext (mem_ker.mp hk)
    · exact hs _ hj

/-- Restriction to the distinguished coordinates is injective already over the field. -/
theorem coordinate_unique [Fintype α] (U : Finset α) (E : Submodule F (α → F))
    (h : ∀ x ∈ special O (residue O) residue_surjective E, ∀ j ∉ U, x j = 0)
    (v : α → F) (hv : v ∈ E) (hz : ∀ j ∈ U, v j = 0) : v = 0 := by
  let N : Submodule F (α → F) := {
    carrier := {x | x ∈ E ∧ ∀ j ∈ U, x j = 0}
    add_mem' := fun hx hy => ⟨E.add_mem hx.1 hy.1, fun j hj => by
      simp only [Pi.add_apply,hx.2 j hj,hy.2 j hj,zero_add]⟩
    zero_mem' := ⟨E.zero_mem,fun _ _ => rfl⟩
    smul_mem' := fun c _ hx => ⟨E.smul_mem c hx.1, fun j hj => by simp [hx.2 j hj]⟩ }
  by_contra hn
  have hN : N ≠ ⊥ := by
    intro e
    have hvn : v ∈ N := ⟨hv,hz⟩
    rw [e,Submodule.mem_bot] at hvn
    contradiction
  obtain ⟨a,w,hw,ha⟩ := integral_pivot O hN
  by_cases hm : a ∈ U
  · exact one_ne_zero (ha.symm.trans (Subtype.ext (hw.2 a hm)))
  · have he := h (fun i => residue O (w i)) ⟨w,hw.1,rfl⟩ _ hm
    rw [ha,map_one] at he
    exact one_ne_zero he

variable (T : Table F 5 15) (i : Fin 15) (U : Finset (Cell 5))

theorem plane_graph_exists
    (h : ∀ x, x ∈ special O (residue O) residue_surjective (planes T {i}) ↔
      ∀ z ∉ U, x z = 0) : Nonempty (PlaneGraph T O i U) := by
  have he (u : Cell 5) (hu : u ∈ U) :
      ∃ w : Cell 5 → O, (fun a => (w a : F)) ∈ planes T {i} ∧ w u = 1 ∧
        (∀ j, j ≠ u → residue O (w j) = 0) ∧ ∀ j ∈ U.erase u, w j = 0 := by
    apply lift_column O u _ (notMem_erase _ _)
    rw [insert_erase hu]
    intro j hj
    apply (h _).mpr
    intro z hz
    exact Pi.single_eq_of_ne (show z ≠ j by rintro rfl; contradiction) _
  choose! w hw h1 h2 h3 using he
  let X : Cell 5 → Cell 5 → O := fun u z => if u ∈ U ∧ z ∉ U then w u z else 0
  let b := fun (u z : Cell 5) => (if z = u then (1 : F) else 0) + (X u z : F)
  have inside (u z) (hz : z ∈ U) : X u z = 0 := by simp [X,hz]
  have hb (u) (hu : u ∈ U) : b u ∈ planes T {i} := by
    have hh : b u = fun z => (w u z : F) := by
      funext z
      by_cases hz : z = u
      · subst z; simp [b,inside _ _ hu,h1 u hu]
      by_cases ht : z ∈ U
      · simp [b,hz,inside _ _ ht,h3 u hu z (mem_erase.mpr ⟨hz,ht⟩)]
      · simp [b,hz,X,hu,ht]
    rw [hh]
    exact hw u hu
  refine ⟨⟨X, ?_, inside, fun u z hu => by simp [X,hu], hb, ?_⟩⟩
  · intro u z
    unfold X
    split
    · rename_i hh
      exact h2 u hh.1 z (by rintro rfl; exact hh.2 hh.1)
    · exact map_zero _
  · intro v hv z hz
    have hv' := (planes T {i}).sub_mem hv
      ((planes T {i}).sum_mem (t := U) (f := fun u => v u • b u) (fun u hu => (planes T {i}).smul_mem (v u) (hb u hu)))
    have hv0 := coordinate_unique O U _ (fun x hx => (h x).mp hx) _ hv' (by
      intro j hj
      simp [Finset.sum_apply, b, inside _ _ hj, hj])
    have hh := congrFun (sub_eq_zero.mp hv0) z
    rw [hh, Finset.sum_apply]
    exact sum_congr rfl (fun u hu => by
      have hn : z ≠ u := by rintro rfl; contradiction
      simp [b,hn])

theorem PlaneGraph.expand (G : PlaneGraph T O i U) (v : Cell 5 → F) (hv : v ∈ planes T {i}) :
    v = ∑ u ∈ U, v u • (fun z => (if z = u then 1 else 0) + (G.X u z : F)) := by
  funext z
  by_cases hz : z ∈ U
  · simp [Finset.sum_apply, G.inside _ _ hz, hz]
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (G.graph v hv z hz).trans (sum_congr rfl fun u hu => ?_)
    simp [show z ≠ u by rintro rfl; contradiction]

theorem planes_rank {K : Type*} [Field K] {n m : ℕ} (T : Table F n m)
    (h : FreeFactors K T) (I : Finset (Fin m)) (hi : I.card ≤ n) :
    finrank F (planes T I) = I.card * n := by
  rw [planes, finrank_span_eq_card (slot_independent T h I hi), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_fin]

theorem graph_ne {K : Type*} [Field K] (h : FreeFactors K T)
    {j : Fin 15} (hij : i ≠ j) (G : PlaneGraph T O i U) (H : PlaneGraph T O j U) :
    G.X ≠ H.X := by
  intro he
  have hj : planes T {j} ≤ planes T {i} := by
    intro v hv
    rw [PlaneGraph.expand O T j U H v hv, ← he]
    exact Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ (G.basis u hu)
  have hle : planes T {i,j} ≤ planes T {i} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨⟨k,hk⟩,l⟩,rfl⟩
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact mem_planes (mem_singleton_self _) l
    · exact hj (mem_planes (mem_singleton_self _) l)
  have hh := Submodule.finrank_mono hle
  rw [planes_rank T h _ (by simp [hij]), planes_rank T h _ (by simp)] at hh
  simp [hij] at hh

end PermR90P5Border.Bridge

