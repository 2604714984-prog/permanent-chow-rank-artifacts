module
public import PermPaper4Barriers.SmithProjection
public import PermPaper4Barriers.BandGlynn
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Logic.Equiv.Fintype

noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace PermPaper4Barriers.Smith
@[expose] public section

/- Matching words adapted from the frozen X3/X4 file MatchingWords. -/
abbrev Cell (n : ℕ) := Fin n × Fin n
variable {n : ℕ} {K : Type} [CommRing K]

def word (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) : Cell n →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single (i,p i) 1

theorem word_at (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    word s p (i,j) = if i ∈ s ∧ p i = j then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp [word]
  | @insert k s hk ih =>
    rw [word, sum_insert hk, Finsupp.add_apply, Finsupp.single_apply, ← word.eq_def s p, ih]
    by_cases h : k = i
    · subst k
      simp [hk]
    simp [h,Ne.symm h]

theorem word_degree (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :
    (word s p).degree = s.card := by simp [word,map_sum]

theorem recover_word {s t : Finset (Fin n)} {p q : Equiv.Perm (Fin n)}
    (he : word s p = word t q) :
    s = t ∧ (∀ i ∈ s, p i = q i) ∧ s.map p.toEmbedding = t.map q.toEmbedding := by
  have h (i j : Fin n) : (i ∈ s ∧ p i = j) ↔ (i ∈ t ∧ q i = j) := by
    have hi := congrArg (fun f : Cell n →₀ ℕ => f (i,j)) he
    simpa [word_at] using congrArg (· = 1) hi
  have hs (i) (hi : i ∈ s) := (h i (p i)).mp ⟨hi,rfl⟩
  have ht (i) (hi : i ∈ t) := (h i (q i)).mpr ⟨hi,rfl⟩
  refine ⟨Finset.ext fun i => ⟨fun hi => (hs i hi).1,fun hi => (ht i hi).1⟩,
    fun i hi => (hs i hi).2.symm,?_⟩
  ext j
  simp only [mem_map,Equiv.coe_toEmbedding]
  exact exists_congr fun i => h i j

theorem matching_product (s : Finset (Fin n)) (p : Equiv.Perm (Fin n)) :
    (∏ i ∈ s, (X (i,p i) : MvPolynomial (Cell n) K)) = monomial (word s p) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [word]
  | @insert i s hi ih =>
    rw [prod_insert hi, ih, word.eq_def (insert i s),sum_insert hi, show (X (i,p i) : MvPolynomial (Cell n) K) =
       monomial (Finsupp.single (i,p i) 1) 1 from rfl,monomial_mul_monomial,one_mul]
    rfl

abbrev Mono (n j : ℕ) := {a : Cell n →₀ ℕ // a.degree = j}

instance monoFinite (n j : ℕ) : Fintype (Mono n j) :=
  Fintype.ofEquiv _ (Sym.equivNatSum (Cell n) j)

abbrev Side (n j : ℕ) := ↥(powersetCard j (univ : Finset (Fin n)))

abbrev Minor (n j : ℕ) := Side n j × Side n j

variable {j : ℕ}

theorem side_card (s : Side n j) : s.val.card = j := (mem_powersetCard.mp s.property).2

def matchingPerm (u : Minor n j) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.exists_map_finset_eq u.1.val u.2.val (by rw [side_card,side_card])).choose

theorem match_perm (u : Minor n j) : u.1.val.map (matchingPerm u).toEmbedding = u.2.val :=
  (Equiv.Perm.exists_map_finset_eq u.1.val u.2.val (by rw [side_card,side_card])).choose_spec

/-- Supports of the size-j subpermanents. -/
def minors (n j : ℕ) : Blocks (Mono n j) (Minor n j) where
  supp u := {a | ∃ p : Equiv.Perm (Fin n), word u.1.val p = a.val ∧
    u.1.val.map p.toEmbedding = u.2.val}
  pivot u := ⟨word u.1.val (matchingPerm u),by rw [word_degree,side_card]⟩
  isolated u v := by
    constructor
    · rintro ⟨p,hp,hq⟩
      obtain ⟨he,_,ht⟩ := recover_word hp
      rw [hq,match_perm] at ht
      exact Prod.ext (Subtype.ext he.symm) (Subtype.ext ht.symm)
    rintro rfl
    exact ⟨_,rfl,match_perm _⟩

def complete (d e : Cell n →₀ ℕ) : Prop :=
  ∃ p : Equiv.Perm (Fin n), d + e = word univ p

theorem split_word {d e : Cell n →₀ ℕ} (p : Equiv.Perm (Fin n))
    (hp : d + e = word univ p) :
    ∃ s : Finset (Fin n), e = word s p ∧ d = word (univ \ s) p := by
  let s := univ.filter (fun i => e (i,p i) = 1)
  have h (i j : Fin n) : d (i,j) + e (i,j) = if p i = j then 1 else 0 := by
    rw [← Finsupp.add_apply,hp,word_at]
    simp
  refine ⟨s,?_,?_⟩
  · ext ⟨i,j⟩
    rw [word_at]
    by_cases hij : p i = j
    · subst j
      have hi := h i (p i)
      simp [s] at hi ⊢
      split <;> omega
    have hi := h i j
    simp [hij] at hi ⊢
    omega
  ext ⟨i,j⟩
  rw [word_at]
  by_cases hij : p i = j
  · subst j
    have hi := h i (p i)
    simp [s] at hi ⊢
    split <;> omega
  have hi := h i j
  simp [hij] at hi ⊢
  omega

theorem splice (s : Finset (Fin n)) (p q : Equiv.Perm (Fin n))
    (h : s.map p.toEmbedding = s.map q.toEmbedding) :
    complete (word (univ \ s) p) (word s q) := by
  let f := fun i => if i ∈ s then q i else p i
  have cross (i j) (hi : i ∈ s) (hj : j ∉ s) : q i ≠ p j := by
    intro he
    have hq : p j ∈ s.map q.toEmbedding := mem_map.mpr ⟨i,hi,he⟩
    rw [← h] at hq
    obtain ⟨k,hk,hkj⟩ := mem_map.mp hq
    exact hj (p.injective hkj ▸ hk)
  have hf : Function.Injective f := by
    intro i j hij
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact q.injective (by simpa [f,hi,hj] using hij)
    · exact (cross i j hi hj (by simpa [f,hi,hj] using hij)).elim
    · exact (cross j i hj hi (by simpa [f,hi,hj] using hij.symm)).elim
    exact p.injective (by simpa [f,hi,hj] using hij)
  let r := Equiv.ofBijective f ⟨hf,Finite.injective_iff_surjective.mp hf⟩
  refine ⟨r,?_⟩
  ext ⟨i,j⟩
  rw [Finsupp.add_apply,word_at,word_at,word_at]
  change _ = if i ∈ univ ∧ f i = j then 1 else 0
  by_cases hi : i ∈ s <;> simp [f,hi]

theorem complete_iff (u : Minor n j) (p : Equiv.Perm (Fin n))
    (h : u.1.val.map p.toEmbedding = u.2.val) (e : Mono n j) :
    complete (word (univ \ u.1.val) p) e.val ↔ e ∈ (minors n j).supp u := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨s,he,hs⟩ := split_word r hr
    obtain ⟨hu,_,hv⟩ := recover_word hs
    have hs' : s = u.1.val := by
      ext i
      simpa using not_congr (Finset.ext_iff.mp hu i).symm
    subst s
    rw [map_sdiff,map_sdiff,map_univ_equiv,map_univ_equiv,h] at hv
    exact ⟨r,he.symm,Finset.ext fun i => by
      simpa using not_congr (Finset.ext_iff.mp hv i).symm⟩
  rintro ⟨q,hq,ht⟩
  rw [← hq]
  exact splice _ p q (h.trans ht.symm)

theorem row_shape (d : Cell n →₀ ℕ) (e : Mono n j) (he : complete d e.val) :
    ∃ u : Minor n j, ∀ a : Mono n j, complete d a.val ↔ a ∈ (minors n j).supp u := by
  obtain ⟨p,hp⟩ := he
  obtain ⟨s,hs,hd⟩ := split_word p hp
  have hcard : s.card = j := by rw [← word_degree s p,← hs,e.property]
  let u : Minor n j := (⟨s,mem_powersetCard.mpr ⟨subset_univ _,hcard⟩⟩,
    ⟨s.map p.toEmbedding,mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map,hcard]⟩⟩)
  refine ⟨u,?_⟩
  rw [hd]
  exact complete_iff u p rfl

end
end PermPaper4Barriers.Smith
