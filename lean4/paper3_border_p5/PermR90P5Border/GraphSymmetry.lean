module

public import PermR90P5Border.TenSieve

/-! Symmetry of the graph-difference mixed block on physical rectangles.
Rows and columns keep their original labels, including all twenty outside cells. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Finset Expansion

namespace Sieve

variable {k : Type*} [Field k] {T U : Grid} {A : Family}

def Opp (p : Boards 5 2) (z u : Cell 5) :=
  p.1.val = {z.1,u.1} ∧ p.2.val = {z.2,u.2}

def onBoard (p : Boards 5 2) (w : Cell 5) := w.1 ∈ p.1.val ∧ w.2 ∈ p.2.val

abbrev Shift (k : Type*) := Cell 5 → Cell 5 → k

open scoped Classical in
def prod (p : Boards 5 2) (X : Shift k) (z w : Cell 5) :=
  ∑ u : Cell 5, if Opp p z u then X u w else 0

def Symm (A : Family) (U : Grid) (X : Shift k) :=
  ∀ p ∈ A, ∀ z ∉ U, ∀ w ∉ U, prod p X z w = prod p X w z

def Restricted (U : Grid) (X : Shift k) :=
  ∀ u z, X u z ≠ 0 → u ∈ U ∧ z ∉ U

/-- The uniform shift is given on all cells, with zero outside the relevant block. -/
def stripe (i : Fin 5) : Grid := ({i} : Line) ×ˢ (univ : Line)

def RowShift (U T : Grid) (X : Shift k) :=
  ∃ (i j : Fin 5) (c : k), i ≠ j ∧ c ≠ 0 ∧ U = stripe i ∧ T = stripe i ∪ stripe j ∧
    ∀ a b, X a b = if a.1 = i ∧ b = (j,a.2) then c else 0

def trans (X : Shift k) : Shift k := fun a b => X a.swap b.swap

def Uniform (U T : Grid) (X : Shift k) :=
  RowShift U T X ∨ RowShift (flip U) (flip T) (trans X)

variable {p : Boards 5 2} {z w u v : Cell 5} {X : Shift k}

theorem opp_unique (h : Opp p z u) (h' : Opp p z v) : u = v := by
  have ha : z.1 ≠ u.1 := card_pair_eq_two_iff.mp (h.1 ▸ p.1.property)
  have hb : z.2 ≠ u.2 := card_pair_eq_two_iff.mp (h.2 ▸ p.2.property)
  have hi : u.1 ∈ p.1.val := by simp [h.1]
  have hj : u.2 ∈ p.2.val := by simp [h.2]
  rw [h'.1] at hi
  rw [h'.2] at hj
  exact Prod.ext (mem_singleton.mp ((mem_insert.mp hi).resolve_left ha.symm))
    (mem_singleton.mp ((mem_insert.mp hj).resolve_left hb.symm))

theorem prod_opp (h : Opp p z u) (X : Shift k) (w : Cell 5) : prod p X z w = X u w := by
  rw [prod, sum_eq_single_of_mem u (mem_univ _), ite_eq_left h]
  intro u' _ h'
  exact ite_eq_right (fun h'' => h' (opp_unique h'' h))

theorem symm_support (h : Symm A U X) (hp : p ∈ A) (hz : z ∉ U) (hw : w ∉ U)
    (ho : Opp p z u) (hx : X u w ≠ 0) : onBoard p w := by
  by_contra hh
  apply hx
  rw [← prod_opp ho X w, h p hp z hz w hw]
  exact sum_eq_zero (fun a _ => ite_eq_right (fun e => hh (by simp [onBoard,e.1,e.2])))

theorem symm_edge (h : Symm A U X) (hp : p ∈ A) (hz : z ∉ U) (hw : w ∉ U)
    (ho : Opp p z u) (ho' : Opp p w v) : X u w = X v z := by
  rw [← prod_opp ho X w, h p hp z hz w hw, prod_opp ho']

theorem trans_prod (p : Boards 5 2) (X : Shift k) (z w : Cell 5) :
    prod p.swap (trans X) z w = prod p X z.swap w.swap := by
  apply Fintype.sum_equiv (Equiv.prodComm (Fin 5) (Fin 5))
  intro u
  simp [trans, Opp, and_comm]
  congr 1

theorem trans_symm (h : Symm A U X) : Symm (flip A) (flip U) (trans X) := by
  intro p hp z hz w hw
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  rw [trans_prod,trans_prod]
  exact h q hq z.swap (fun he => hz (flip_mem.mpr he)) w.swap (fun he => hw (flip_mem.mpr he))

theorem trans_restricted (h : Restricted U X) : Restricted (flip U) (trans X) := by
  intro u z hx
  have hh := h u.swap z.swap hx
  exact ⟨flip_mem.mpr hh.1, fun he => hh.2 (flip_mem.mp he)⟩

theorem trans_ne_zero (h : X ≠ 0) : trans X ≠ 0 := by
  intro h'
  apply h
  funext u z
  exact congrFun (congrFun h' u.swap) z.swap

theorem cap_le (t u v : Profile) : total t u v ≤ raw t := by
  calc
    total t u v ≤ t.b.choose 2 + t.c.choose 2 + t.c.choose 2 +
        t.d.choose 2 + t.d.choose 2 + t.d.choose 2 +
        t.e.choose 2 + t.e.choose 2 + t.e.choose 2 + t.e.choose 2 := by
      unfold total cap
      repeat' first | apply Nat.add_le_add | exact Nat.sub_le _ _
    _ = raw t := by unfold raw; omega

theorem large_shape (ht : T.card = 10) (hA : 8 ≤ A.card) (h : Fits A T U U)
    {e : Equiv.Perm (Fin 5)} (he : Antitone (degree T ∘ e)) (h₃ : 3 ≤ degree T (e 0)) :
    degrees T e ∈ large := by
  have hm := hA.trans ((total_bound h e).trans (cap_le _ _ _))
  exact List.mem_filter.mpr ⟨sorted_shape T he,
    decide_eq_true ⟨h₃, (degree_sum _ _).trans ht, hm⟩⟩

theorem wide_shape : large.all (fun t => decide (5 ≤ t.a → t.b = 5)) = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
theorem short_shape : large.all (fun t => (fives t).all
    (fun u => decide (8 ≤ total t u u → t.d ≤ 1))) = true := by
  decide +kernel

@[simp] theorem in_stripe {i : Fin 5} {a : Cell 5} : a ∈ stripe i ↔ a.1 = i := by
  cases a
  simp [stripe, eq_comm]

theorem stripe_sub {i : Fin 5} (h : degree T i = 5) : stripe i ⊆ T := by
  have hl : line T i = univ := eq_univ_of_card _ (by simpa [degree] using h)
  rintro ⟨j,c⟩ hj
  have : j = i := in_stripe.mp hj
  subst j
  exact inline.mp (by rw [hl]; simp)

theorem stripe_union_card {i j : Fin 5} (h : i ≠ j) :
    (stripe i ∪ stripe j).card = 10 := by
  have hd : Disjoint (stripe i) (stripe j) :=
    disjoint_left.mpr (fun _ ha hb => h ((in_stripe.mp ha).symm.trans (in_stripe.mp hb)))
  rw [card_union_of_disjoint hd]
  simp [stripe]

theorem two_stripes {i : Fin 5} (ht : T.card = 10) (hu : stripe i ⊆ T)
    (hA : 8 ≤ A.card) (h : Fits A T (stripe i) (stripe i)) :
    ∃ j, i ≠ j ∧ T = stripe i ∪ stripe j := by
  let e := Tuple.sortDesc (degree T)
  have he : Antitone (degree T ∘ e) := Tuple.antitone_sortDesc _
  have hi : degree T i = 5 := by
    have hs : line T i = univ := eq_univ_of_forall (fun c => inline.mpr (hu (by simp)))
    simp [degree,hs]
  have hmax : 5 ≤ degree T (e 0) := by
    obtain ⟨a,ha⟩ := e.surjective i
    exact hi.ge.trans (ha ▸ he (Fin.zero_le a))
  have h₀ : degree T (e 0) = 5 :=
    le_antisymm ((card_le_univ _).trans (by simp)) hmax
  have hl := large_shape ht hA h he ((by decide : 3 ≤ 5).trans hmax)
  have h₁ : degree T (e 1) = 5 :=
    of_decide_eq_true (List.all_eq_true.mp wide_shape _ hl) hmax
  obtain ⟨j,hj,hj'⟩ : ∃ j, i ≠ j ∧ degree T j = 5 := by
    by_cases hh : i = e 0
    · exact ⟨e 1, hh ▸ e.injective.ne (by decide : (0 : Fin 5) ≠ 1), h₁⟩
    · exact ⟨e 0,hh,h₀⟩
  exact ⟨j,hj,(eq_of_subset_of_card_le (union_subset hu (stripe_sub hj'))
    (ht.le.trans (stripe_union_card hj).ge)).symm⟩

def hitPairs (A : Family) := A.image (fun p => p.2.val)

theorem in_pair {i j : Fin 5} (hij : i ≠ j) (h : Fits A (stripe i ∪ stripe j) U U)
    {p : Boards 5 2} (hp : p ∈ A) : p.1.val = {i,j} := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < p.2.val.card by rw [p.2.property]; decide)
  apply eq_of_subset_of_card_le _ (by rw [card_pair hij,p.1.property])
  intro r hr
  simpa using h.support p hp r hr c hc

theorem few_missing {i j : Fin 5} (hij : i ≠ j) (h : Fits A (stripe i ∪ stripe j) U U)
    (hA : 8 ≤ A.card) : (powersetCard 2 univ \ hitPairs A).card ≤ 2 := by
  have h₀ : hitPairs A ⊆ powersetCard 2 univ := by
    intro e he
    obtain ⟨p,_,rfl⟩ := mem_image.mp he
    exact mem_powersetCard.mpr ⟨subset_univ _,p.2.property⟩
  have h₁ : (hitPairs A).card = A.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    exact Prod.ext (Subtype.ext ((in_pair hij h hp).trans (in_pair hij h hq).symm))
      (Subtype.ext he)
  rw [card_sdiff_of_subset h₀,h₁,card_powersetCard,card_univ,Fintype.card_fin,
    show Nat.choose 5 2 = 10 by decide]
  omega

theorem available {i j : Fin 5} (hij : i ≠ j) (h : Fits A (stripe i ∪ stripe j) U U)
    {a b : Fin 5} (hab : a ≠ b) (hm : {a,b} ∉ powersetCard 2 univ \ hitPairs A) :
    ∃ p ∈ A, p.1.val = {i,j} ∧ p.2.val = {a,b} := by
  have hx : ({a,b} : Line) ∈ hitPairs A := by
    by_contra he
    exact hm (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair hab⟩,he⟩)
  obtain ⟨p,hp,hr⟩ := mem_image.mp hx
  exact ⟨p,hp,in_pair hij h hp,hr⟩

theorem row_shift {i j : Fin 5} (hij : i ≠ j)
    (h : Fits A (stripe i ∪ stripe j) (stripe i) (stripe i)) (hA : 8 ≤ A.card)
    (hs : Symm A (stripe i) X) (hr : Restricted (stripe i) X) (hne : X ≠ 0) :
    RowShift (stripe i) (stripe i ∪ stripe j) X := by
  let M := powersetCard 2 univ \ hitPairs A
  have hM : M.card ≤ 2 := few_missing hij h hA
  have ht (a b : Fin 5) (hab : a ≠ b) (hm : {a,b} ∉ M) :
      X (i,a) (j,a) = X (i,b) (j,b) := by
    obtain ⟨p,hp,h₁,h₂⟩ := available hij h hab hm
    exact symm_edge hs hp (by simp [hij.symm]) (by simp [hij.symm])
      (by simp [Opp,h₁,h₂,pair_comm]) (by simp [Opp,h₁,h₂,pair_comm])
  have he (a : Fin 5) : X (i,a) (j,a) = X (i,0) (j,0) := by
    obtain ⟨b,hb,hb',hm,hm'⟩ := Five.common_neighbor M hM a 0
    exact (ht a b hb.symm hm).trans (ht 0 b hb'.symm hm').symm
  have hd (a b) : X a b ≠ 0 → a.1 = i ∧ b = (j,a.2) := by
    obtain ⟨a,c⟩ := a
    obtain ⟨b,d⟩ := b
    intro hx
    obtain ⟨ha,hb⟩ := hr _ _ hx
    have ha' : a = i := in_stripe.mp ha
    have hb' : b ≠ i := fun he => hb (in_stripe.mpr he)
    subst a
    obtain ⟨r,hc,hd,hm,_⟩ := Five.common_neighbor M hM c d
    obtain ⟨p,hp,h₁,h₂⟩ := available hij h hc.symm hm
    have ho : Opp p (j,r) (i,c) := by simp [Opp,h₁,h₂,pair_comm]
    have hq := symm_support hs hp (by simp [hij.symm]) hb ho hx
    simp [onBoard,h₁,h₂,hb',hd.symm] at hq
    exact ⟨rfl, Prod.ext hq.1 hq.2⟩
  have hx (a b) : X a b = if a.1 = i ∧ b = (j,a.2) then X (i,0) (j,0) else 0 := by
    split
    · rename_i h
      rw [h.2, show a = (i,a.2) from Prod.ext h.1 rfl]
      exact he _
    · rename_i h
      exact not_ne_iff.mp (fun hn => h (hd a b hn))
  refine ⟨i,j,X (i,0) (j,0),hij,?_,rfl,rfl,hx⟩
  intro hz
  apply hne
  funext a b
  rw [hx,hz,ite_self]
  rfl

def crossGrid (I J : Line) (i c : Fin 5) : Grid :=
  (({i} : Line) ×ˢ J) ∪ (I ×ˢ ({c} : Line))

theorem cross_mem {I J : Line} {i c r d : Fin 5} :
    (r,d) ∈ crossGrid I J i c ↔ (r = i ∧ d ∈ J) ∨ (r ∈ I ∧ d = c) := by
  simp [crossGrid,eq_comm,and_comm]

theorem flip_cross (I J : Line) (i c : Fin 5) :
    flip (crossGrid I J i c) = crossGrid J I c i := by
  ext ⟨r,d⟩
  rw [flip_mem,cross_mem,cross_mem]
  grind

theorem high_row {I J : Line} {i c : Fin 5} (hJ : J.card = 3)
    (hu : crossGrid I J i c ⊆ T) : 3 ≤ degree T i := by
  rw [← hJ]
  apply card_le_card
  intro d hd
  exact inline.mpr (hu (cross_mem.mpr (Or.inl ⟨rfl,hd⟩)))

theorem cross_row_max {I J : Line} {i c : Fin 5} (hJ : J.card = 3)
    (hc : c ∈ J) (a : Fin 5) : degree (crossGrid I J i c) a ≤ 3 := by
  rw [← hJ]
  apply card_le_card
  intro d hd
  rcases cross_mem.mp (inline.mp hd) with h | h
  · exact h.2
  · exact h.2.symm ▸ hc

theorem cross_rows {I J : Line} {i c : Fin 5} (hI : I.card = 3) (hJ : J.card = 3)
    (hc : c ∈ J) (ht : T.card = 10) (hu : (crossGrid I J i c).card = 5)
    (hU : crossGrid I J i c ⊆ T) (hA : 8 ≤ A.card)
    (h : Fits A T (crossGrid I J i c) (crossGrid I J i c)) :
    ∀ b ∈ A, b.1.val ⊆ I := by
  let e := Tuple.sortDesc (degree T)
  have he : Antitone (degree T ∘ e) := Tuple.antitone_sortDesc _
  have hmax : 3 ≤ degree T (e 0) := by
    obtain ⟨a,ha⟩ := e.surjective i
    exact (high_row hJ hU).trans (ha ▸ he (Fin.zero_le a))
  have hl := large_shape ht hA h he hmax
  have hu' := fill e hU hu
  have hm := hA.trans (total_bound h e)
  have hsmall : degree T (e 3) ≤ 1 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp short_shape _ hl) _ hu') hm
  have hmax' := cross_row_max (I := I) (i := i) hJ hc
  have h₃ : degree (crossGrid I J i c) (e 3) = 0 ∧ degree (crossGrid I J i c) (e 4) = 0 := by
    rcases profile_cert (sorted_shape T he) ((degree_sum _ _).trans ht) hu' hu' hm with
      h' | h' | h' | h'
    · exact ((not_le.mpr hmax) h').elim
    · exact ((show ¬ 5 ≤ 3 by decide) (h'.1.ge.trans (hmax' (e 0)))).elim
    · exact ((show ¬ 5 ≤ 3 by decide) (h'.1.ge.trans (hmax' (e 1)))).elim
    · exact ⟨h'.2.1,h'.2.2.1⟩
  have hh : I = {e 0,e 1,e 2} := by
    apply eq_of_subset_of_card_le _ (by simp [hI])
    intro r hr
    exact three_rows (p := e) h₃.1 h₃.2 (r,c) (cross_mem.mpr (Or.inr ⟨hr,rfl⟩))
  intro b hb r hr
  have hdegree : 2 ≤ degree T r := by
    rw [← b.2.property]
    exact card_le_card (fun d hd => inline.mpr (h.support b hb r hr d hd))
  rw [hh]
  obtain ⟨r,rfl⟩ := e.surjective r
  have hr' : r < 3 := by
    by_contra! h'
    exact (not_le.mpr hdegree) ((he h').trans hsmall)
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

def rectList (I J : Line) : Family :=
  univ.filter (fun r : Level 5 2 => r.val ⊆ I) ×ˢ univ.filter (fun c : Level 5 2 => c.val ⊆ J)

theorem rect_mem {I J : Line} : p ∈ rectList I J ↔ p.1.val ⊆ I ∧ p.2.val ⊆ J := by
  simp [rectList]

theorem corner_missing {I J : Line} {i c : Fin 5}
    (h : Fits A T (crossGrid I J i c) (crossGrid I J i c)) {b : Boards 5 2}
    (hi : i ∉ b.1.val) (hc : c ∉ b.2.val) : b ∉ A := by
  intro hb
  obtain ⟨r,s,hrs,he⟩ := card_eq_two.mp b.1.property
  obtain ⟨d,e,hde,hf⟩ := card_eq_two.mp b.2.property
  have h₁ := h.diagonal _ hb r (by simp [he]) s (by simp [he]) hrs
    d (by simp [hf]) e (by simp [hf]) hde
  simp [he,hf] at hi hc
  simp [cross_mem,Ne.symm hi.1,Ne.symm hi.2,Ne.symm hc.1,Ne.symm hc.2] at h₁

theorem cross_hit {I J : Line} {i c : Fin 5} (hI : I.card = 3) (hJ : J.card = 3)
    (hi : i ∈ I) (hc : c ∈ J) (ht : T.card = 10) (hu : (crossGrid I J i c).card = 5)
    (hU : crossGrid I J i c ⊆ T) (hA : 8 ≤ A.card)
    (h : Fits A T (crossGrid I J i c) (crossGrid I J i c)) {b : Boards 5 2}
    (hb : b ∈ rectList I J) (hbi : i ∈ b.1.val) : b ∈ A := by
  let q : Boards 5 2 := (⟨I.erase i,by rw [card_erase_of_mem hi,hI]⟩,
    ⟨J.erase c,by rw [card_erase_of_mem hc,hJ]⟩)
  have hni : i ∉ q.1.val := notMem_erase _ _
  have hn : q ∉ A := corner_missing h hni (notMem_erase _ _)
  have hr := cross_rows hI hJ hc ht hu hU hA h
  have hf := flip_fits h
  have hu' := (flip_card _).trans hu
  have hU' := flip_sub hU
  rw [flip_cross] at hf hu' hU'
  have hs := cross_rows hJ hI hi ((flip_card _).trans ht) hu' hU'
    (hA.trans (flip_card A).ge) hf
  have hall : insert q A = rectList I J := by
    apply eq_of_subset_of_card_le
    · intro p hp
      apply rect_mem.mpr
      rcases mem_insert.mp hp with rfl|hp
      · exact ⟨erase_subset _ _,erase_subset _ _⟩
      · exact ⟨hr p hp,hs p.swap (flip_mem.mpr hp)⟩
    · rw [rectList,card_product,contained,contained,hI,hJ,card_insert_of_notMem hn]
      exact Nat.succ_le_succ hA
  rw [← hall] at hb
  exact (mem_insert.mp hb).resolve_left (fun he => hni (he ▸ hbi))

theorem alternatives {I : Line} {i : Fin 5} (hI : I.card = 3) (hi : i ∈ I) :
    ∃ r ∈ I, ∃ s ∈ I, r ≠ i ∧ s ≠ i ∧ r ≠ s := by
  obtain ⟨r,s,hrs,he⟩ := card_eq_two.mp (show (I.erase i).card = 2 by
    rw [card_erase_of_mem hi,hI])
  have hr := mem_erase.mp (show r ∈ I.erase i by simp [he])
  have hs := mem_erase.mp (show s ∈ I.erase i by simp [he])
  exact ⟨r,hr.2,s,hs.2,hr.1,hs.1,hrs⟩

/-- Two rectangles with distinct outside rows leave no possible nonzero
output on a horizontal arm, including the center. -/
theorem cross_horizontal {I J : Line} {i c : Fin 5} (hI : I.card = 3) (hJ : J.card = 3)
    (hi : i ∈ I) (hc : c ∈ J) (ht : T.card = 10) (hu : (crossGrid I J i c).card = 5)
    (hU : crossGrid I J i c ⊆ T) (hA : 8 ≤ A.card)
    (h : Fits A T (crossGrid I J i c) (crossGrid I J i c))
    (hs : Symm A (crossGrid I J i c) X) (hr : Restricted (crossGrid I J i c) X)
    (d : Fin 5) (hd : d ∈ J) (w : Cell 5) : X (i,d) w = 0 := by
  by_contra hx
  have hw := (hr _ _ hx).2
  obtain ⟨r,hr,s,hs',hri,hsi,hrs⟩ := alternatives hI hi
  obtain ⟨e,he,hec,hed⟩ : ∃ e ∈ J, e ≠ c ∧ e ≠ d := by
    obtain ⟨a,ha,b,hb,hac,hbc,hab⟩ := alternatives hJ hc
    by_cases had : a = d
    · exact ⟨b,hb,hbc,had ▸ hab.symm⟩
    · exact ⟨a,ha,hac,had⟩
  have hm (t : Fin 5) (ht' : t ∈ I) (hti : t ≠ i) : w.1 = t := by
    let q : Boards 5 2 := (⟨{t,i},card_pair hti⟩,⟨{e,d},card_pair hed⟩)
    have hq : q ∈ rectList I J := rect_mem.mpr
      ⟨by simp [q,insert_subset_iff,ht',hi], by simp [q,insert_subset_iff,he,hd]⟩
    have hb := cross_hit hI hJ hi hc ht hu hU hA h hq (by simp [q])
    have ha := symm_support hs hb (show (t,e) ∉ crossGrid I J i c by
      simp [cross_mem,hti,hec]) hw (show Opp q (t,e) (i,d) from ⟨rfl,rfl⟩) hx
    have h₁ : w.1 = t ∨ w.1 = i := by simpa [q] using ha.1
    have h₂ : w.2 ∈ J := (rect_mem.mp hq).2 ha.2
    exact h₁.resolve_right (fun h' => hw (cross_mem.mpr (Or.inl ⟨h',h₂⟩)))
  exact hrs ((hm r hr hri).symm.trans (hm s hs' hsi))

theorem cross_vanish (ht : T.card = 10) (hu : U.card = 5) (hU : U ⊆ T)
    (hA : 8 ≤ A.card) (h : Fits A T U U) (hs : Symm A U X) (hr : Restricted U X)
    (hc : Cross U) : X = 0 := by
  obtain ⟨I,J,i,c,hI,hJ,hi,hc,hU'⟩ := hc
  change U = crossGrid I J i c at hU'
  subst U
  have hf := flip_fits h
  have hu' := (flip_card _).trans hu
  have hU' := flip_sub hU
  have hs' := trans_symm hs
  have hr' := trans_restricted hr
  rw [flip_cross] at hf hu' hU' hs' hr'
  funext u w
  change X u w = 0
  by_contra hx
  rcases cross_mem.mp (hr _ _ hx).1 with ⟨ha,hd⟩ | ⟨hd,ha⟩
  · obtain ⟨r,d⟩ := u
    change r = i at ha
    subst r
    exact hx (cross_horizontal hI hJ hi hc ht hu hU hA h hs hr d hd w)
  · obtain ⟨r,d⟩ := u
    change d = c at ha
    subst d
    exact hx (cross_horizontal hJ hI hc hi ((flip_card _).trans ht) hu' hU'
      (hA.trans (flip_card A).ge) hf hs' hr' r hd w.swap)

theorem uniform (ht : T.card = 10) (hu : U.card = 5) (hU : U ⊆ T)
    (hA : 8 ≤ A.card) (h : Fits A T U U) (hs : Symm A U X) (hr : Restricted U X)
    (hne : X ≠ 0) : Axis U ∧ Uniform U T X := by
  have ha : Axis U := (ten_sieve ht hu hu hU hU hA h).2.resolve_right
    (fun hc => hne (cross_vanish ht hu hU hA h hs hr hc))
  refine ⟨ha,?_⟩
  rcases ha with ⟨i,hi⟩ | ⟨i,hi⟩
  · change U = stripe i at hi
    subst U
    obtain ⟨j,hij,rfl⟩ := two_stripes ht hU hA h
    exact Or.inl (row_shift hij h hA hs hr hne)
  · have he : flip U = stripe i := by
      ext ⟨r,d⟩
      rw [flip_mem,hi,in_stripe]
      simp [eq_comm]
    have hf := flip_fits h
    have hU' := flip_sub hU
    have hs' := trans_symm hs
    have hr' := trans_restricted hr
    rw [he] at hf hU' hs' hr'
    obtain ⟨j,hij,hj⟩ := two_stripes ((flip_card _).trans ht) hU'
      (hA.trans (flip_card A).ge) hf
    rw [hj] at hf
    right
    rw [he,hj]
    exact row_shift hij hf (hA.trans (flip_card A).ge) hs' hr' (trans_ne_zero hne)

end Sieve
end PermR90P5Border.Bridge
