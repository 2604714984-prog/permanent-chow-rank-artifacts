module

public import PermR90P5Border.BoardShadow

/-! The ten-cell sieve for the two limiting five-planes. Instead of enumerating
all ten-cell boards, we count the forbidden diagonals row pair by row pair,
certify the remaining degree profiles, and also use the transposed count. -/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Expansion

namespace Sieve

abbrev Grid := Finset (Cell 5)
abbrev Family := Finset (Boards 5 2)
abbrev Line := Finset (Fin 5)

/-- Both diagonals are tested in both orders. The last disjunction is
equivalent, after reversing the two endpoints, to the monomial test
for membership in the sum of the two symmetric squares and the product
of the intersection with the ten-plane. -/
structure Fits (A : Family) (T U V : Grid) : Prop where
  support : ∀ b ∈ A, ∀ i ∈ b.1.val, ∀ c ∈ b.2.val, (i,c) ∈ T
  diagonal : ∀ b ∈ A, ∀ i ∈ b.1.val, ∀ j ∈ b.1.val, i ≠ j →
    ∀ c ∈ b.2.val, ∀ d ∈ b.2.val, c ≠ d → (i,c) ∈ U ∨ (j,d) ∈ V

def Axis (U : Grid) :=
  (∃ i, U = ({i} : Line) ×ˢ (univ : Line)) ∨ (∃ c, U = (univ : Line) ×ˢ ({c} : Line))

def Cross (U : Grid) :=
  ∃ (I J : Line) (i c : Fin 5), I.card = 3 ∧ J.card = 3 ∧ i ∈ I ∧ c ∈ J ∧
    U = (({i} : Line) ×ˢ J) ∪ (I ×ˢ ({c} : Line))

def pair (z : Cell 5) : Line := {z.1,z.2}

theorem pair_card (X Y : Line) :
    (((X \ Y) ×ˢ Y).image pair).card = (X \ Y).card * Y.card := by
  rw [← card_product]
  apply card_image_of_injOn
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz he
  simp only [Finset.mem_coe, mem_product, mem_sdiff] at hx hz
  change ({x,y} : Line) = {z,w} at he
  have h : x = z ∨ x = w := by
    have : x ∈ ({z,w} : Line) := by rw [← he]; simp
    simpa using this
  have h' : y = z ∨ y = w := by
    have : y ∈ ({z,w} : Line) := by rw [← he]; simp
    simpa using this
  exact Prod.ext (h.resolve_right (fun he => hx.1.2 (he ▸ hz.2)))
    (h'.resolve_left (fun he => hz.1.2 (he ▸ hx.2)))

/-- All pairs from X outside Y to Y, as well as the pairs internal
to the intersection, have to be missing. These are disjoint charges. -/
theorem missing (S X Y : Line) (R : Finset Line)
    (hX : X ⊆ S) (hY : Y ⊆ S) (hR : R ⊆ powersetCard 2 S)
    (hf : ∀ e ∈ R, ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → e ≠ {x,y}) :
    R.card + (X \ Y).card * Y.card + (X ∩ Y).card.choose 2 ≤ S.card.choose 2 := by
  let Z := ((X \ Y) ×ˢ Y).image pair
  let D := powersetCard 2 (X ∩ Y)
  have hZ : Z ⊆ powersetCard 2 S := by
    intro e he
    obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp he
    simp only [mem_product,mem_sdiff] at h
    have hn : x ≠ y := fun he => h.1.2 (he ▸ h.2)
    exact mem_powersetCard.mpr ⟨by simp [pair,insert_subset_iff,hX h.1.1,hY h.2], by simp [pair,hn]⟩
  have hD : D ⊆ powersetCard 2 S := by
    intro e he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    exact mem_powersetCard.mpr ⟨hs.trans (inter_subset_left.trans hX),hc⟩
  have h1 : Disjoint R Z := by
    apply disjoint_left.mpr
    intro e h h'
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h'
    simp only [mem_product,mem_sdiff] at hxy
    exact hf _ h x hxy.1.1 y hxy.2 (fun he => hxy.1.2 (he ▸ hxy.2)) rfl
  have h2 : Disjoint (R ∪ Z) D := by
    apply disjoint_left.mpr
    intro e h h'
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp h'
    rcases mem_union.mp h with h|h
    · obtain ⟨x,y,hn,rfl⟩ := card_eq_two.mp hc
      exact hf _ h x (mem_inter.mp (hs (by simp))).1 y (mem_inter.mp (hs (by simp))).2 hn rfl
    · obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp h
      exact (mem_sdiff.mp (mem_product.mp hxy).1).2 (mem_inter.mp (hs (by simp [pair]))).2
  have h := card_le_card (union_subset (union_subset hR hZ) hD)
  rw [card_union_of_disjoint h2,card_union_of_disjoint h1,card_powersetCard] at h
  simpa only [Z,D,pair_card,card_powersetCard] using h

/-- The minimum is attained by nesting the smaller set in the larger. -/
theorem omissions : ∀ x y i : Fin 6, i.val ≤ y.val → y.val ≤ x.val →
    (x.val-y.val)*y.val + y.val.choose 2 ≤ (x.val-i.val)*y.val + i.val.choose 2 := by
  decide +kernel

theorem missing_le (S X Y : Line) (R : Finset Line) (small : Y.card ≤ X.card)
    (hX : X ⊆ S) (hY : Y ⊆ S) (hR : R ⊆ powersetCard 2 S)
    (hf : ∀ e ∈ R, ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → e ≠ {x,y}) :
    R.card + ((X.card-Y.card)*Y.card + Y.card.choose 2) ≤ S.card.choose 2 := by
  have h := missing S X Y R hX hY hR hf
  have h₀ (L : Line) : L.card < 6 :=
    (card_le_univ L).trans_lt (by simp)
  have hu : (X.card-Y.card)*Y.card + Y.card.choose 2 ≤
      (X.card-(X ∩ Y).card)*Y.card + (X ∩ Y).card.choose 2 :=
    omissions ⟨_,h₀ X⟩ ⟨_,h₀ Y⟩ ⟨_,h₀ (X ∩ Y)⟩ (card_le_card inter_subset_right) small
  rw [show X.card-(X ∩ Y).card = (X \ Y).card by
    rw [← card_sdiff_add_card_inter X Y, Nat.add_sub_cancel]] at hu
  omega

def omitCount (x y : ℕ) := (x-y)*y + y.choose 2

def loss (k u v : ℕ) :=
  if k-v ≤ k-u then omitCount (k-u) (k-v) else omitCount (k-v) (k-u)

theorem coverage (S U V : Line) (R : Finset Line) (hR : R ⊆ powersetCard 2 S)
    (h : ∀ e ∈ R, ∀ c ∈ e, ∀ d ∈ e, c ≠ d → c ∈ U ∨ d ∈ V) :
    R.card + loss S.card U.card V.card ≤ S.card.choose 2 := by
  have hsub (L : Line) : S.card - L.card ≤ (S \ L).card := by
    have h := card_sdiff_add_card_inter S L
    have h' : (S ∩ L).card ≤ L.card := card_le_card inter_subset_right
    omega
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (hsub U)
  obtain ⟨Y,hY,hy⟩ := exists_subset_card_eq (hsub V)
  have hs := hX.trans sdiff_subset
  have ht := hY.trans sdiff_subset
  have hf : ∀ e ∈ R, ∀ x ∈ X, ∀ y ∈ Y, x ≠ y → e ≠ {x,y} := by
    intro e he x hx y hy hne heq
    subst e
    exact (mem_sdiff.mp (hY hy)).2 ((h _ he x (by simp) y (by simp) hne).resolve_left
      (mem_sdiff.mp (hX hx)).2)
  unfold loss
  rw [← hx, ← hy]
  split
  · exact missing_le _ _ _ R ‹_› hs ht hR hf
  · rename_i hne
    apply missing_le _ _ _ R (not_le.mp hne).le ht hs hR
    intro e he y hy x hx hxy
    rw [pair_comm]
    exact hf _ he x hx y hy hxy.symm

def cap (k ui vi uj vj : ℕ) :=
  k.choose 2 - max (loss k ui vj) (loss k vi uj)

structure Profile where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def Profile.sum (u : Profile) := u.a+u.b+u.c+u.d+u.e

def total (t u v : Profile) :=
  cap t.b u.a v.a u.b v.b +
  cap t.c u.a v.a u.c v.c +
  cap t.c u.b v.b u.c v.c +
  cap t.d u.a v.a u.d v.d +
  cap t.d u.b v.b u.d v.d +
  cap t.d u.c v.c u.d v.d +
  cap t.e u.a v.a u.e v.e +
  cap t.e u.b v.b u.e v.e +
  cap t.e u.c v.c u.e v.e +
  cap t.e u.d v.d u.e v.e

def raw (t : Profile) :=
  t.b.choose 2 + 2*t.c.choose 2 + 3*t.d.choose 2 + 4*t.e.choose 2

def shapes : List Profile :=
  (List.range 6).flatMap fun a =>
  (List.range (a+1)).flatMap fun b =>
  (List.range (b+1)).flatMap fun c =>
  (List.range (c+1)).flatMap fun d =>
  (List.range (d+1)).map fun e => ⟨a,b,c,d,e⟩

def fills (t : Profile) : List Profile :=
  (List.range (t.a+1)).flatMap fun a =>
  (List.range (t.b+1)).flatMap fun b =>
  (List.range (t.c+1)).flatMap fun c =>
  (List.range (t.d+1)).flatMap fun d =>
  (List.range (t.e+1)).map fun e => ⟨a,b,c,d,e⟩

abbrev conclusion (t u v : Profile) :=
  (u.a = 5 ∧ v.a = 5) ∨ (u.b = 5 ∧ v.b = 5) ∨
  (t.b ≤ 3 ∧ u.d = 0 ∧ u.e = 0 ∧ v.d = 0 ∧ v.e = 0 ∧
    ((u.a = 3 ∧ v.a = 3) ∨ (u.b = 3 ∧ v.b = 3) ∨ (u.c = 3 ∧ v.c = 3)))

def fives (t : Profile) := (fills t).filter (fun u => u.sum == 5)

def large := shapes.filter (fun t => decide (2 < t.a ∧ t.sum = 10 ∧ 8 ≤ raw t))

/- The all-twos shape is deliberately left for the transposed count. -/
set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
theorem profile_check : large.all (fun t =>
    (fives t).all fun u => (fives t).all fun v =>
      decide (8 ≤ total t u v → conclusion t u v)) = true := by
  decide +kernel

theorem profile_cert {t u v : Profile} (ht : t ∈ shapes) (hT : t.sum = 10)
    (hu : u ∈ fives t) (hv : v ∈ fives t) (h : 8 ≤ total t u v) :
    t.a ≤ 2 ∨ conclusion t u v := by
  by_cases hl : t.a ≤ 2
  · exact Or.inl hl
  have hm : total t u v ≤ raw t := by
    calc
      total t u v ≤ t.b.choose 2 + t.c.choose 2 + t.c.choose 2 + t.d.choose 2 + t.d.choose 2 + t.d.choose 2 + t.e.choose 2 + t.e.choose 2 + t.e.choose 2 + t.e.choose 2 := by
        unfold total cap
        repeat' first | apply Nat.add_le_add | exact Nat.sub_le _ _
      _ = raw t := by unfold raw; omega
  have ht' : t ∈ large := List.mem_filter.mpr
    ⟨ht, decide_eq_true ⟨not_le.mp hl,hT,h.trans hm⟩⟩
  have hb := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    profile_check t ht') u hu) v hv
  exact Or.inr (of_decide_eq_true hb h)

/-- Count the present columns of a physical row. -/
def line (T : Grid) (i : Fin 5) : Line := univ.filter (fun c => (i,c) ∈ T)

theorem inline {T : Grid} {i c : Fin 5} : c ∈ line T i ↔ (i,c) ∈ T := by simp [line]

def degree (T : Grid) (i : Fin 5) := (line T i).card

def degrees (T : Grid) (p : Equiv.Perm (Fin 5)) : Profile :=
  ⟨degree T (p 0), degree T (p 1), degree T (p 2), degree T (p 3), degree T (p 4)⟩

theorem degree_sum (T : Grid) (p : Equiv.Perm (Fin 5)) : (degrees T p).sum = T.card := by
  have h : T.card = ∑ i, degree T i := by
    calc
      T.card = ∑ x : Cell 5, if x ∈ T then 1 else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]; simp
      _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [degree, line, ← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h, ← Equiv.sum_comp p (degree T)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero, Nat.add_assoc,
    degrees, Profile.sum]
  rfl

theorem sorted_shape (T : Grid) {p : Equiv.Perm (Fin 5)} (hp : Antitone (degree T ∘ p)) :
    degrees T p ∈ shapes := by
  refine List.mem_flatMap.mpr ⟨degree T (p 0), List.mem_range.mpr ((card_le_univ _).trans_lt
    (by simp)), List.mem_flatMap.mpr ⟨degree T (p 1), List.mem_range.mpr (Nat.lt_succ_of_le
    (hp (by decide : (0 : Fin 5) ≤ 1))), List.mem_flatMap.mpr ⟨degree T (p 2),
    List.mem_range.mpr (Nat.lt_succ_of_le (hp (by decide : (1 : Fin 5) ≤ 2))),
    List.mem_flatMap.mpr ⟨degree T (p 3), List.mem_range.mpr (Nat.lt_succ_of_le
    (hp (by decide : (2 : Fin 5) ≤ 3))), List.mem_map.mpr ⟨degree T (p 4),
    List.mem_range.mpr (Nat.lt_succ_of_le (hp (by decide : (3 : Fin 5) ≤ 4))), rfl⟩⟩⟩⟩⟩

theorem fill {T U : Grid} (p : Equiv.Perm (Fin 5)) (h : U ⊆ T) (hu : U.card = 5) :
    degrees U p ∈ fives (degrees T p) := by
  have hm (i) : degree U i ∈ List.range (degree T i + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le (card_le_card
      (show line U i ⊆ line T i from fun _ hx => inline.mpr (h (inline.mp hx)))))
  refine List.mem_filter.mpr ⟨?_,by simp [degree_sum,hu]⟩
  exact List.mem_flatMap.mpr ⟨_,hm (p 0),List.mem_flatMap.mpr ⟨_,hm (p 1),
    List.mem_flatMap.mpr ⟨_,hm (p 2),List.mem_flatMap.mpr ⟨_,hm (p 3),
    List.mem_map.mpr ⟨_,hm (p 4),rfl⟩⟩⟩⟩⟩

/-- Natural enumeration of row pairs, grouped by their larger endpoint. -/
def lex : Fin 10 → Level 5 2 :=
  ![⟨{0,1},by decide⟩,⟨{0,2},by decide⟩,⟨{1,2},by decide⟩,⟨{0,3},by decide⟩,
    ⟨{1,3},by decide⟩,⟨{2,3},by decide⟩,⟨{0,4},by decide⟩,⟨{1,4},by decide⟩,
    ⟨{2,4},by decide⟩,⟨{3,4},by decide⟩]

theorem lex_injective : Function.Injective lex := by
  change ∀ ⦃i j : Fin 10⦄, lex i = lex j → i = j
  decide +kernel

def rows (p : Equiv.Perm (Fin 5)) : Fin 10 ≃ Level 5 2 :=
  let f := fun i => (⟨(lex i).val.map p.toEmbedding,
    by rw [card_map, (lex i).property]⟩ : Level 5 2)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ he => lex_injective (Subtype.ext
      (Finset.map_injective p.toEmbedding (congrArg Subtype.val he))),
      by rw [level_size,Fintype.card_fin]; decide⟩)

def pairs (A : Family) (r : Level 5 2) := (Shadow.row A r).image Subtype.val

theorem pair_size (A : Family) (r : Level 5 2) : (pairs A r).card = Shadow.count A r :=
  card_image_of_injective _ Subtype.val_injective

theorem mem_pairs {A : Family} {r : Level 5 2} {e : Line} (he : e ∈ pairs A r) :
    ∃ c : Level 5 2, (r,c) ∈ A ∧ c.val = e := by
  obtain ⟨c,hc,rfl⟩ := mem_image.mp he
  exact ⟨c,(mem_filter.mp hc).2,rfl⟩

theorem row_bound {T U V : Grid} {A : Family} (h : Fits A T U V) {i j : Fin 5}
    {r : Level 5 2} (hr : r.val = {i,j}) :
    Shadow.count A r ≤ cap (degree T j) (degree U i) (degree V i) (degree U j) (degree V j) := by
  have hne : i ≠ j := card_pair_eq_two_iff.mp (hr ▸ r.property)
  have hi : i ∈ r.val := by simp [hr]
  have hj : j ∈ r.val := by simp [hr]
  have hR : pairs A r ⊆ powersetCard 2 (line T j) := by
    intro e he
    obtain ⟨c,hc,rfl⟩ := mem_pairs he
    exact mem_powersetCard.mpr ⟨fun d hd => inline.mpr (h.support _ hc j hj d hd), c.property⟩
  have h₁ := coverage (line T j) (line U i) (line V j) (pairs A r) hR (by
    intro e he c hc d hd hcd
    obtain ⟨s,hs,rfl⟩ := mem_pairs he
    rw [inline,inline]
    exact h.diagonal _ hs i hi j hj hne c hc d hd hcd)
  have h₂ := coverage (line T j) (line V i) (line U j) (pairs A r) hR (by
    intro e he c hc d hd hcd
    obtain ⟨s,hs,rfl⟩ := mem_pairs he
    rw [inline,inline]
    exact (h.diagonal _ hs j hj i hi hne.symm d hd c hc hcd.symm).symm)
  rw [← pair_size]
  unfold cap degree
  omega

theorem total_bound {T U V : Grid} {A : Family} (h : Fits A T U V) (p : Equiv.Perm (Fin 5)) :
    A.card ≤ total (degrees T p) (degrees U p) (degrees V p) := by
  rw [Shadow.ten_total A (rows p)]
  unfold total
  repeat' apply Nat.add_le_add
  · exact row_bound h (i := p 0) (j := p 1) (by
      change ({0,1} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 0) (j := p 2) (by
      change ({0,2} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 1) (j := p 2) (by
      change ({1,2} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 0) (j := p 3) (by
      change ({0,3} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 1) (j := p 3) (by
      change ({1,3} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 2) (j := p 3) (by
      change ({2,3} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 0) (j := p 4) (by
      change ({0,4} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 1) (j := p 4) (by
      change ({1,4} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 2) (j := p 4) (by
      change ({2,4} : Line).map p.toEmbedding = _
      simp)
  · exact row_bound h (i := p 3) (j := p 4) (by
      change ({3,4} : Line).map p.toEmbedding = _
      simp)

/-- A row has five entries in a five-plane exactly when it is the whole plane. -/
theorem full {U : Grid} {i : Fin 5} (hc : U.card = 5) (h : degree U i = 5) :
    U = ({i} : Line) ×ˢ (univ : Line) := by
  have hl : line U i = univ := eq_univ_of_card _ (by simpa [degree] using h)
  symm
  apply eq_of_subset_of_card_le _ (by simp [hc])
  rintro ⟨j,c⟩ hj
  have : j = i := mem_singleton.mp (mem_product.mp hj).1
  subst j
  exact inline.mp (by rw [hl]; simp)

def Thin (T : Grid) := ∀ i, degree T i ≤ 2

def Sparse (T : Grid) := ∃ i, ∀ j, j ≠ i → degree T j ≤ 3

def Half (U V : Grid) := ∃ (I : Line) (i : Fin 5), I.card = 3 ∧ i ∈ I ∧
  degree U i = 3 ∧ degree V i = 3 ∧ (∀ x ∈ U, x.1 ∈ I) ∧ (∀ x ∈ V, x.1 ∈ I)

theorem three_rows {U : Grid} {p : Equiv.Perm (Fin 5)} (h : degree U (p 3) = 0)
    (h' : degree U (p 4) = 0) : ∀ x ∈ U, x.1 ∈ ({p 0,p 1,p 2} : Line) := by
  rintro ⟨i,c⟩ hi
  obtain ⟨i,rfl⟩ := p.surjective i
  have hh : degree U (p i) ≠ 0 := (card_pos.mpr ⟨c,inline.mpr hi⟩).ne'
  fin_cases i <;> first | exact (hh h).elim | exact (hh h').elim | simp

theorem one_axis {A : Family} {T U V : Grid}
    (ht : T.card = 10) (hu : U.card = 5) (hv : V.card = 5) (hU : U ⊆ T) (hV : V ⊆ T)
    (hA : 8 ≤ A.card) (h : Fits A T U V) :
    (U = V ∧ Axis U) ∨ (Sparse T ∧ (Thin T ∨ Half U V)) := by
  let p := Tuple.sortDesc (degree T)
  have hp : Antitone (degree T ∘ p) := Tuple.antitone_sortDesc _
  have hs := profile_cert (sorted_shape T hp) ((degree_sum _ _).trans ht) (fill p hU hu)
    (fill p hV hv) (hA.trans (total_bound h p))
  have hrow (i : Fin 5) (h : degree U i = 5 ∧ degree V i = 5) : U = V ∧ Axis U :=
    ⟨(full hu h.1).trans (full hv h.2).symm, Or.inl ⟨i,full hu h.1⟩⟩
  rcases hs with hthin | ha | hb | ⟨hs,hu3,hu4,hv3,hv4,hc⟩
  · have h₂ : Thin T := by
      intro i
      obtain ⟨j,rfl⟩ := p.surjective i
      exact (hp (show 0 ≤ j from Fin.zero_le j)).trans hthin
    exact Or.inr ⟨⟨0,fun j _ => (h₂ j).trans (by decide)⟩,Or.inl h₂⟩
  · exact Or.inl (hrow (p 0) ha)
  · exact Or.inl (hrow (p 1) hb)
  · have h₃ : Sparse T := by
      refine ⟨p 0, ?_⟩
      intro i hi
      obtain ⟨j,rfl⟩ := p.surjective i
      have hj : j ≠ 0 := fun h => hi (congrArg p h)
      exact (hp (show 1 ≤ j by omega)).trans hs
    refine Or.inr ⟨h₃, Or.inr ?_⟩
    have hn : ({p 0,p 1,p 2} : Line).card = 3 := by simp
    have hI := three_rows (U := U) (p := p) hu3 hu4
    have hJ := three_rows (U := V) (p := p) hv3 hv4
    rcases hc with h0 | h1 | h2
    · exact ⟨_, p 0, hn, by simp, h0.1, h0.2, hI, hJ⟩
    · exact ⟨_, p 1, hn, by simp, h1.1, h1.2, hI, hJ⟩
    · exact ⟨_, p 2, hn, by simp, h2.1, h2.2, hI, hJ⟩

def flip {α : Type*} [DecidableEq α] (S : Finset (α × α)) := S.image Prod.swap

theorem flip_mem {α : Type*} [DecidableEq α] {S : Finset (α × α)} {x y : α} :
    (x,y) ∈ flip S ↔ (y,x) ∈ S := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,ha,he⟩ := mem_image.mp h
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at he
    rwa [← he.1, ← he.2]
  · intro h
    exact mem_image.mpr ⟨_, h, rfl⟩

theorem flip_flip {α : Type*} [DecidableEq α] (S : Finset (α × α)) : flip (flip S) = S := by
  ext ⟨i,j⟩
  rw [flip_mem,flip_mem]

theorem flip_card {α : Type*} [DecidableEq α] (S : Finset (α × α)) : (flip S).card = S.card :=
  card_image_of_injective _ (Equiv.prodComm α α).injective

theorem flip_sub {U T : Grid} (h : U ⊆ T) : flip U ⊆ flip T := image_mono _ h

theorem flip_fits {A : Family} {T U V : Grid} (h : Fits A T U V) :
    Fits (flip A) (flip T) (flip U) (flip V) := by
  constructor
  · rintro ⟨r,c⟩ hr i hi j hj
    exact flip_mem.mpr (h.support (c,r) (flip_mem.mp hr) j hj i hi)
  · rintro ⟨r,c⟩ hr i hi j hj hij a ha b hb hab
    rw [flip_mem,flip_mem]
    exact h.diagonal (c,r) (flip_mem.mp hr) a ha b hb hab i hi j hj hij

theorem flip_axis {U : Grid} (h : Axis (flip U)) : Axis U := by
  rcases h with ⟨i,hi⟩ | ⟨j,hj⟩
  · refine Or.inr ⟨i, ?_⟩
    ext ⟨a,b⟩
    rw [← flip_mem,hi]
    simp
  · refine Or.inl ⟨j, ?_⟩
    ext ⟨a,b⟩
    rw [← flip_mem,hj]
    simp

def shared (T : Grid) (r : Level 5 2) : Line :=
  univ.filter (fun c => r.val ⊆ line (flip T) c)

theorem contained (L : Line) :
    (univ.filter (fun r : Level 5 2 => r.val ⊆ L)).card = L.card.choose 2 := by
  rw [← card_powersetCard, ← card_image_of_injective _ (Subtype.val_injective :
    Function.Injective (fun r : Level 5 2 => r.val))]
  congr 1
  ext e
  constructor
  · intro he
    obtain ⟨r,hm,rfl⟩ := mem_image.mp he
    exact mem_powersetCard.mpr ⟨(mem_filter.mp hm).2,r.property⟩
  · intro he
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp he
    exact mem_image.mpr ⟨⟨e,hc⟩,mem_filter.mpr ⟨mem_univ _,hs⟩,rfl⟩

/-- Count a common column of a row pair first by rows, then by columns. -/
theorem moment (T : Grid) :
    ∑ r, (shared T r).card = ∑ c, (degree (flip T) c).choose 2 := by
  simp only [degree,← contained]
  simp only [shared, card_eq_sum_ones, sum_filter]
  rw [sum_comm]

theorem shared_le {T : Grid} (ht : Sparse T) (r : Level 5 2) :
    (shared T r).card ≤ 3 := by
  obtain ⟨i,hi⟩ := ht
  have hj : ∃ j ∈ r.val, j ≠ i := by
    by_contra! he
    have hs : r.val ⊆ {i} := fun j hm => mem_singleton.mpr (he j hm)
    have hc := card_le_card hs
    rw [r.property,card_singleton] at hc
    omega
  obtain ⟨j,hjr,hji⟩ := hj
  apply le_trans _ (hi j hji)
  apply card_le_card
  intro c hc
  exact inline.mpr (flip_mem.mp (inline.mp ((mem_filter.mp hc).2 hjr)))

theorem clash {A : Family} {T U V : Grid} (h : Fits A T U V) (hA : 8 ≤ A.card)
    (hs : Sparse T) (ht : Thin (flip T)) : False := by
  have h₀ {a : ℕ} (ha : a ≤ 3) : a.choose 2 ≤ a := by interval_cases a <;> decide
  have h₁ {a : ℕ} (ha : a ≤ 2) : a.choose 2 ≤ 1 := by interval_cases a <;> decide
  have hl : A.card ≤ 5 := by
    calc
      A.card = ∑ r, Shadow.count A r := Shadow.size A
      _ ≤ ∑ r, (shared T r).card := by
        apply sum_le_sum
        intro r _
        have hp : pairs A r ⊆ powersetCard 2 (shared T r) := by
          intro e he
          obtain ⟨c,hc,rfl⟩ := mem_pairs he
          refine mem_powersetCard.mpr ⟨?_, c.property⟩
          intro d hd
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          intro i hi
          exact inline.mpr (flip_mem.mpr (h.support _ hc i hi d hd))
        have hh := card_le_card hp
        rw [pair_size,card_powersetCard] at hh
        exact hh.trans (h₀ (shared_le hs r))
      _ = _ := moment T
      _ ≤ ∑ _ : Fin 5, 1 := sum_le_sum fun i _ => h₁ (ht i)
      _ = 5 := by simp
  omega

theorem cross_eq {U : Grid} {I J : Line} {i c : Fin 5}
    (hu : U.card = 5) (hI : I.card = 3) (hJ : J.card = 3) (hi : i ∈ I) (hc : c ∈ J)
    (hrow : degree U i = 3) (hcol : degree (flip U) c = 3)
    (hr : ∀ x ∈ U, x.1 ∈ I) (hs : ∀ x ∈ flip U, x.1 ∈ J) :
    U = (({i} : Line) ×ˢ J) ∪ (I ×ˢ ({c} : Line)) := by
  have hh : line U i = J := eq_of_subset_of_card_le
    (fun a ha => hs (a,i) (flip_mem.mpr (inline.mp ha))) (by rw [hJ]; exact hrow.ge)
  have hh' : line (flip U) c = I := eq_of_subset_of_card_le
    (fun a ha => hr (a,c) (flip_mem.mp (inline.mp ha))) (by rw [hI]; exact hcol.ge)
  symm
  apply eq_of_subset_of_card_le
  · rintro ⟨a,b⟩ hab
    rcases mem_union.mp hab with h|h
    · obtain ⟨ha,hb⟩ := mem_product.mp h
      have : a = i := mem_singleton.mp ha
      subst a
      exact inline.mp (hh.symm ▸ hb)
    · obtain ⟨ha,hb⟩ := mem_product.mp h
      have : b = c := mem_singleton.mp hb
      subst b
      exact flip_mem.mp (inline.mp (hh'.symm ▸ ha))
  · have h := card_union_add_card_inter (({i} : Line) ×ˢ J) (I ×ˢ ({c} : Line))
    have h' : (({i} : Line) ×ˢ J) ∩ (I ×ˢ ({c} : Line)) = {(i,c)} := by
      ext ⟨a,b⟩
      simp only [mem_inter,mem_product,mem_singleton,Prod.mk.injEq]
      exact ⟨fun h => ⟨h.1.1,h.2.2⟩,by rintro ⟨rfl,rfl⟩; exact ⟨⟨rfl,hc⟩,hi,rfl⟩⟩
    rw [h',card_singleton] at h
    rw [card_product,card_product,card_singleton,card_singleton,hI,hJ] at h
    omega

end Sieve

open Sieve

/-- Every physical pair supporting at least eight admissible rectangles on
ten cells has identical five-planes, either an axis or a 3-by-3 cross. -/
theorem ten_sieve {A : Sieve.Family} {T U V : Sieve.Grid}
    (ht : T.card = 10) (hu : U.card = 5) (hv : V.card = 5) (hU : U ⊆ T) (hV : V ⊆ T)
    (hA : 8 ≤ A.card) (h : Sieve.Fits A T U V) :
    U = V ∧ (Sieve.Axis U ∨ Sieve.Cross U) := by
  rcases one_axis ht hu hv hU hV hA h with ⟨he,ha⟩ | ⟨hs,hf⟩
  · exact ⟨he,Or.inl ha⟩
  rcases one_axis ((flip_card T).trans ht) ((flip_card U).trans hu) ((flip_card V).trans hv)
      (flip_sub hU) (flip_sub hV) (hA.trans (flip_card A).ge) (flip_fits h) with
    ⟨he,ha⟩ | ⟨hs',hf'⟩
  · exact ⟨by simpa only [Sieve.flip_flip] using congrArg Sieve.flip he, Or.inl (flip_axis ha)⟩
  rcases hf with h₂ | ⟨I,i,hI,hi,hui,hvi,hrU,hrV⟩
  · exact (Sieve.clash (flip_fits h) (hA.trans (flip_card A).ge) hs'
      (by rw [Sieve.flip_flip]; exact h₂)).elim
  rcases hf' with h₂ | ⟨J,c,hJ,hc,huc,hvc,hcU,hcV⟩
  · exact (Sieve.clash h hA hs h₂).elim
  have eU := cross_eq hu hI hJ hi hc hui huc hrU hcU
  have eV := cross_eq hv hI hJ hi hc hvi hvc hrV hcV
  exact ⟨eU.trans eV.symm,Or.inr ⟨I,J,i,c,hI,hJ,hi,hc,eU⟩⟩

end PermR90P5Border.Bridge
