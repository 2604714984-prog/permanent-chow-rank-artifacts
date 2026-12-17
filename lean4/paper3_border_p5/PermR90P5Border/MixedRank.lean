module

public import PermR90P5Border.ComplementaryArcAnd14

/-! The mixed-block obstruction on all five columns. A nonzero off-diagonal entry
is tested on the entire incident star. For a diagonal map, every edge crossing
two different diagonal values is detected in the quotient. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge.Mixed
open Finset LinearMap Module

abbrev Q (k : Type*) := Fin 5 → Fin 5 → k

variable {k : Type*} [Field k]

/-- The subspace of symmetric zero-diagonal matrices, for both the pure edges
and the quotient of a mixed row block. -/
def edges (k : Type*) [Field k] : Submodule k (Q k) where
  carrier := {h | (∀ i, h i i = 0) ∧ ∀ i j, h i j = h j i}
  zero_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨fun i => by simp [hx,hy], fun i j => by simp only [Pi.add_apply, sx i j, sy i j]⟩
  smul_mem' := by
    rintro a x ⟨hx,sx⟩
    exact ⟨fun i => by simp [hx], fun i j => by simp only [Pi.smul_apply,sx i j]⟩

theorem mem_edges {h : Q k} :
    h ∈ edges k ↔ (∀ i, h i i = 0) ∧ ∀ i j, h i j = h j i := Iff.rfl

def delta (D : Q k) : Q k →ₗ[k] Q k where
  toFun h b j := ∑ i, D b i * h i j
  map_add' h h' := by ext; simp [mul_add,sum_add_distrib]
  map_smul' a h := by ext; simp [mul_sum, mul_left_comm]

theorem delta_apply (D h : Q k) (b j : Fin 5) :
    delta D h b j = ∑ i, D b i * h i j := rfl

def IsScalar (D : Q k) := ∃ c, ∀ i j, D i j = if i = j then c else 0

def edge (k : Type*) [Field k] (i j : Fin 5) : Q k :=
  fun x y => if x = i ∧ y = j ∨ x = j ∧ y = i then 1 else 0

theorem edge_mem {i j : Fin 5} (hij : i ≠ j) : edge k i j ∈ edges k := by
  constructor
  · intro x
    rw [edge, ite_eq_right]; grind
  · intro x y
    unfold edge
    grind

abbrev Upper := {p : Fin 5 × Fin 5 // p.1 < p.2}

def upper (k : Type*) [Field k] : Q k →ₗ[k] (Upper → k) where
  toFun h p := h p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_edges_le (k : Type*) [Field k] : finrank k (edges k) ≤ 10 := by
  have hi : Function.Injective ((upper k).domRestrict (edges k)) := by
    intro x y h
    have hh (i j : Fin 5) (hij : i < j) : x.val i j = y.val i j :=
      congrFun h ⟨(i,j),hij⟩
    apply Subtype.ext
    funext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hh i j hij
    · rw [x.property.1,y.property.1]
    · rw [x.property.2 i j, y.property.2 i j, hh j i hji]
  exact (finrank_le_finrank_of_injective hi).trans_eq (by
    rw [finrank_pi]
    decide)

abbrev Others (i : Fin 5) := {j : Fin 5 // j ≠ i}

theorem card_others (i : Fin 5) : Fintype.card (Others i) = 4 := by
  simp [Others]

/-- Build a four-dimensional family in the mixed quotient by testing the
original edge vectors. -/
theorem four_of_edges (D : Q k) (i : Fin 5) (v : Others i → Q k)
    (hv : ∀ x, v x ∈ edges k)
    (h : ∀ c : Others i → k, delta D (∑ x, c x • v x) ∈ edges k → ∀ x, c x = 0) :
    4 ≤ leak ((edges k).map (delta D)) (edges k) := by
  let f := (edges k).mkQ.comp (delta D)
  have hi : LinearIndependent k (fun x => f (v x)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply h c
    rw [← Submodule.ker_mkQ (edges k)]
    apply mem_ker.mpr
    change f (∑ x, c x • v x) = 0
    rw [map_sum]
    simp_rw [map_smul]
    exact hc
  rw [← card_others i, ← finrank_span_eq_card hi, leak]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨x,rfl⟩
  exact ⟨_,⟨_,hv x,rfl⟩,rfl⟩

theorem off_diagonal (D : Q k) {b i : Fin 5} (hbi : b ≠ i) (hD : D b i ≠ 0) :
    4 ≤ leak ((edges k).map (delta D)) (edges k) := by
  apply four_of_edges D i (fun x => edge k i x.val) (fun x => edge_mem x.property.symm)
  intro c hc
  let A := ∑ x : Others i, c x • edge k i x.val
  have hcol (r : Fin 5) (l : Others i) : A r l.val = if r = i then c l else 0 := by
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edge, l.property,
      and_false, or_false]
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · simp [mul_ite]
    · intro x _ hx
      rw [ite_eq_right, mul_zero]
      exact fun h => hx (Subtype.ext h.2.symm)
  have hval (r : Fin 5) (l : Others i) : delta D A r l.val = D r i * c l := by
    simp only [delta_apply, hcol, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  change delta D A ∈ edges k at hc
  let b' : Others i := ⟨b,hbi⟩
  have hb : c b' = 0 := by
    apply (mul_eq_zero.mp ((hval b b').symm.trans (hc.1 b))).resolve_left hD
  intro l
  apply (mul_eq_zero.mp (show D b i * c l = 0 from ?_)).resolve_left hD
  rw [← hval, hc.2, show b = b'.val from rfl, hval, hb, mul_zero]

theorem diagonal (D : Q k) (hd : ∀ i j, i ≠ j → D i j = 0)
    {i j : Fin 5} (hne : D i i ≠ D j j) :
    4 ≤ leak ((edges k).map (delta D)) (edges k) := by
  classical
  let g : Others i → Fin 5 := fun x => if D x x = D i i then j else i
  have hg (x : Others i) : D (g x) (g x) ≠ D x x := by
    unfold g
    split
    · rename_i h
      rw [h]
      exact hne.symm
    · exact Ne.symm ‹_›
  have diff (x : Others i) : g x ≠ x.val := by
    intro h
    exact hg x (by rw [h])
  have uncross (x y : Others i) (h : g x = y.val) : g y ≠ x.val := by
    have hj : j = y.val := by
      unfold g at h
      split at h
      · exact h
      · exact (y.property h.symm).elim
    unfold g
    rw [ite_eq_right (show D y y ≠ D i i by rw [← hj]; exact hne.symm)]
    exact x.property.symm
  apply four_of_edges D i (fun x => edge k (g x) x.val) (fun x => edge_mem (diff x))
  intro c hc
  let A := ∑ x, c x • edge k (g x) x.val
  have hv (x : Others i) : A (g x) x.val = c x := by
    simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edge]
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · simp
    · intro y _ hy
      rw [ite_eq_right, mul_zero]
      exact fun h => h.elim (fun e => hy (Subtype.ext e.2.symm)) (fun e => uncross x y e.1 e.2.symm)
  have hA : A ∈ edges k := (edges k).sum_mem fun x _ =>
    (edges k).smul_mem _ (edge_mem (diff x))
  have hval (r l : Fin 5) : delta D A r l = D r r * A r l := by
    rw [delta_apply, sum_eq_single_of_mem r (mem_univ _)]
    exact fun a _ h => by rw [hd r a h.symm, zero_mul]
  change delta D A ∈ edges k at hc
  intro x
  have e := hc.2 (g x) x.val
  rw [hval,hval,hA.2 x.val (g x),hv] at e
  by_contra hn
  exact hg x (mul_right_cancel₀ hn e)

theorem rank_four (D : Q k) (h : ¬ IsScalar D) :
    4 ≤ leak ((edges k).map (delta D)) (edges k) := by
  by_cases hd : ∀ i j, i ≠ j → D i j = 0
  · by_cases hc : ∀ i, D i i = D 0 0
    · exact (h ⟨D 0 0, fun i j => by
        by_cases hij : i = j
        · rw [hij, ite_eq_left rfl, hc j]
        · rw [ite_eq_right hij, hd _ _ hij]⟩).elim
    push Not at hc
    obtain ⟨i,hi⟩ := hc
    exact diagonal D hd hi
  push Not at hd
  obtain ⟨b,i,hbi,hD⟩ := hd
  exact off_diagonal D hbi hD

/-- A non-scalar direction costs at least four dimensions on the ten edges and
loses at most the codimension when restricted to a subspace of them. -/
theorem restricted_loss (D : Q k) (h : ¬ IsScalar D) (C : Submodule k (Q k)) :
    hit C (edges k) ≤ leak (C.map (delta D)) (edges k) + 6 := by
  let f := (edges k).mkQ.comp (delta D)
  let H := edges k
  have hr (E : Submodule k (Q k)) :
      leak (E.map (delta D)) H + hit E (ker f) = finrank k E := by
    have he := restricted_rank f E
    rw [domRestrict, range_comp, Submodule.range_subtype] at he
    unfold leak
    rw [← Submodule.map_comp]
    exact he
  have hd := dim_edges_le k
  have h4 := rank_four D h
  have h1 := hr H
  have h2 := hr (C ⊓ H)
  have h3 := hit_mono (ker f) (inf_le_right : C ⊓ H ≤ H)
  have h5 := leak_mono H (Submodule.map_mono (f := delta D) (inf_le_left : C ⊓ H ≤ C))
  change 4 ≤ leak (H.map (delta D)) H at h4
  change finrank k H ≤ 10 at hd
  change finrank k ↥(C ⊓ H) ≤ leak (C.map (delta D)) H + 6
  omega

/-- A single nonzero uniform direction detects all non-edge coordinates. -/
theorem uniform_image (D : Q k) (c : k) (hc : c ≠ 0)
    (hd : ∀ i j, D i j = if i = j then c else 0) (C : Submodule k (Q k)) :
    C.map (delta D) = C := by
  have he (x : Q k) : delta D x = c • x := by
    funext i j
    simp [delta_apply, hd, ite_mul]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [he]
    exact C.smul_mem _ hx
  · intro x hx
    exact ⟨c⁻¹ • x, C.smul_mem _ hx, (he _).trans (smul_inv_smul₀ hc _)⟩

theorem no_squares {C : Submodule k (Q k)} (h : leak C (edges k) = 0) :
    C ≤ edges k := by
  have he := leak_hit C (edges k)
  rw [h, zero_add] at he
  exact (inf_eq_left.mp (Submodule.eq_of_le_of_finrank_eq
    (inf_le_left : C ⊓ edges k ≤ C) he))

/-- Both regular cases follow from the same direction. When s = 10 the
available uniform direction leaves at least nine edges in C. When s = 11
it forces the whole constant space into the zero-diagonal subspace. -/
theorem regular {ι : Type*} (D : ι → Q k) (C : Submodule k (Q k)) {s l : ℕ}
    (hs : 10 ≤ s) (hl : l ≤ 11) (hc : 7 ≤ finrank k C)
    (hfull : s = 10 → 10 ≤ finrank k C)
    (hδ : ∀ i, leak (C.map (delta (D i))) (edges k) ≤ l - s)
    (hw : ∃ (i : ι) (c : k), c ≠ 0 ∧ ∀ a b, D i a b = if a = b then c else 0) :
    (s = 10 → 9 ≤ hit C (edges k)) ∧ (s = 11 → C ≤ edges k) ∧ ∀ i, IsScalar (D i) := by
  obtain ⟨i,c,hci,he⟩ := hw
  have h := hδ i
  rw [uniform_image (D i) c hci he C] at h
  have hb := leak_hit C (edges k)
  refine ⟨fun hs10 => by have := hfull hs10; omega, fun hs11 => no_squares (by omega), ?_⟩
  intro j
  by_contra hn
  have hr := restricted_loss _ hn C
  have hj := hδ j
  by_cases h10 : s = 10
  · have := hfull h10
    omega
  · omega

variable {A : Type*} [AddCommGroup A] [Module k A]

/-- Tensor coordinate equality is detected by all dual vectors. -/
theorem scalar_coordinates (X : Fin 5 → Fin 5 → A)
    (hs : ∀ f : Dual k A, IsScalar (fun b j => f (X j b))) :
    ∀ j b, X j b = if b = j then X 0 0 else 0 := by
  intro j b
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
  intro f
  obtain ⟨c,hc⟩ := hs f
  dsimp only at hc
  rw [map_sub, apply_ite f, map_zero, hc b j, hc 0 0, ite_eq_left rfl, sub_self]

/-- All row blocks use the same nonzero direction witness even if it is supported
on a single row. No assumption on the other rows of the witness is needed. -/
theorem regular_uniform (X : Fin 5 → Fin 5 → Fin 5 → A) (a : Fin 5)
    (C : Submodule k (Q k)) {s l : ℕ}
    (hs : 10 ≤ s) (hl : l ≤ 11) (hc : 7 ≤ finrank k C)
    (hfull : s = 10 → 10 ≤ finrank k C)
    (hδ : ∀ r, r ≠ a → ∀ f : Dual k A,
      leak (C.map (delta (fun b j => f (X j r b)))) (edges k) ≤ l - s)
    (hw : ∃ r, r ≠ a ∧ ∃ (f : Dual k A) (c : k), c ≠ 0 ∧
      ∀ b j, f (X j r b) = if b = j then c else 0) :
    (s = 10 → 9 ≤ hit C (edges k)) ∧ (s = 11 → C ≤ edges k) ∧
    ∀ r, r ≠ a → ∀ j b, X j r b = if b = j then X 0 r 0 else 0 := by
  let D : Others a × Dual k A → Q k := fun i b j => i.2 (X j i.1.val b)
  obtain ⟨r,hr,f,c,hc',he⟩ := hw
  obtain ⟨h1,h2,h3⟩ := regular D C hs hl hc hfull
    (fun i => hδ _ i.1.property i.2) ⟨(⟨r,hr⟩, f), c, hc', he⟩
  exact ⟨h1,h2,fun r hr => scalar_coordinates (fun j b => X j r b) (k := k)
    (fun f => h3 (⟨r,hr⟩, f))⟩

end PermR90P5Border.Bridge.Mixed

