module

public import PermP4Grassmann.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Full ordered derivatives of the raw permanent. A square-free product survives
exactly when the derivatives list the same cells. A set of at most n cells covers
all rows and columns exactly when it is the graph of a permutation. -/

@[expose] public section
noncomputable section
open MvPolynomial Finset
namespace PermP4Grassmann
namespace FullDerivative

variable {K : Type*} [Field K] {ι : Type*} [DecidableEq ι] {n : ℕ}

theorem outside (i : ι) (s : Finset ι) (h : i ∉ s) :
    pderiv i (∏ j ∈ s, X j : MvPolynomial ι K) = 0 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty, pderiv_one]
  | @insert j s hj ih =>
    have hji : j ≠ i := fun e => h (e ▸ mem_insert_self j s)
    have hi : i ∉ s := fun hj' => h (mem_insert_of_mem hj')
    rw [prod_insert hj, pderiv_mul, pderiv_X_of_ne hji, ih hi, zero_mul, mul_zero, add_zero]

theorem inside (i : ι) (s : Finset ι) (h : i ∈ s) :
    pderiv i (∏ j ∈ s, X j : MvPolynomial ι K) = ∏ j ∈ s.erase i, X j := by
  rw [← mul_prod_erase s _ h, pderiv_mul, pderiv_X_self, outside i (s.erase i) (notMem_erase _ _),
    one_mul, mul_zero, add_zero]

section
omit [DecidableEq ι]

def run (l : List ι) (p : MvPolynomial ι K) : MvPolynomial ι K :=
  l.foldl (fun q i => pderiv i q) p

theorem run_cons (i : ι) (l : List ι) (p : MvPolynomial ι K) :
    run (i :: l) p = run l (pderiv i p) := rfl

theorem run_zero (l : List ι) : run l (0 : MvPolynomial ι K) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [run_cons, map_zero, ih]

theorem run_sum {α : Type*} (s : Finset α) (l : List ι) (f : α → MvPolynomial ι K) :
    run l (∑ a ∈ s, f a) = ∑ a ∈ s, run l (f a) := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih => simp only [run_cons, map_sum, ih]

end

theorem run_prod (l : List ι) (s : Finset ι) (h : l.length = s.card) :
    run l (∏ j ∈ s, X j : MvPolynomial ι K) = if l.toFinset = s then 1 else 0 := by
  induction l generalizing s with
  | nil =>
    have hs := card_eq_zero.mp h.symm
    simp [hs, run]
  | cons i l ih =>
    rw [run_cons, List.toFinset_cons]
    rw [List.length_cons] at h
    by_cases hi : i ∈ s
    · have he : l.toFinset = s.erase i ↔ insert i l.toFinset = s := by
        constructor
        · exact fun e => by rw [e, insert_erase hi]
        · intro e
          have hni : i ∉ l.toFinset := by
            intro hmem
            rw [← e, insert_eq_of_mem hmem] at h
            exact Nat.not_succ_le_self _ (h.trans_le l.toFinset_card_le)
          rw [← e, erase_insert hni]
      rw [inside i s hi, ih _ (by rw [card_erase_of_mem hi, ← h]; simp), if_congr he rfl rfl]
    · have he : insert i l.toFinset ≠ s := fun e => hi (e ▸ mem_insert_self i l.toFinset)
      rw [outside i s hi, run_zero, ite_eq_right he]

def graph (σ : Equiv.Perm (Fin n)) : Finset (Cell n) :=
  univ.image (fun i => (i, σ i))

theorem pair_injective (σ : Equiv.Perm (Fin n)) : Function.Injective (fun i => (i, σ i)) :=
  fun _ _ h => congrArg Prod.fst h

theorem graph_card (σ : Equiv.Perm (Fin n)) : (graph σ).card = n := by
  rw [graph, card_image_of_injective _ (pair_injective σ), card_univ, Fintype.card_fin]

theorem mem_graph_iff (σ : Equiv.Perm (Fin n)) (a : Cell n) :
    a ∈ graph σ ↔ σ a.1 = a.2 := by
  rcases a with ⟨i,j⟩
  simp [graph]

theorem graph_injective : Function.Injective (graph (n := n)) := by
  intro σ τ h
  apply Equiv.Perm.ext
  intro i
  have hm : (i, τ i) ∈ graph σ := h.symm ▸ (mem_graph_iff τ (i, τ i)).mpr rfl
  exact (mem_graph_iff _ _).mp hm

theorem projection_bijective (s : Finset (Cell n)) (hs : s.card ≤ n)
    (f : Cell n → Fin n) (hf : s.image f = univ) :
    Function.Bijective (fun a : s => f a.val) := by
  have surj : Function.Surjective (fun a : s => f a.val) := by
    intro i
    obtain ⟨a,ha,hfa⟩ := mem_image.mp (show i ∈ s.image f from hf.symm ▸ mem_univ i)
    exact ⟨⟨a,ha⟩,hfa⟩
  refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨surj, ?_⟩
  exact le_antisymm (by rw [Fintype.card_coe, Fintype.card_fin]; exact hs)
    (Fintype.card_le_of_surjective _ surj)

theorem exists_graph_iff (s : Finset (Cell n)) (hs : s.card ≤ n) :
    (∃ σ, s = graph σ) ↔ s.image Prod.fst = univ ∧ s.image Prod.snd = univ := by
  constructor
  · rintro ⟨σ,rfl⟩
    rw [graph, image_image, image_image]
    exact ⟨image_univ_of_surjective Function.surjective_id, image_univ_of_surjective σ.surjective⟩
  · rintro ⟨h₁,h₂⟩
    let r : s ≃ Fin n := Equiv.ofBijective _ (projection_bijective s hs Prod.fst h₁)
    let c : s ≃ Fin n := Equiv.ofBijective _ (projection_bijective s hs Prod.snd h₂)
    let σ := r.symm.trans c
    have hc := Fintype.card_congr r
    rw [Fintype.card_coe, Fintype.card_fin] at hc
    refine ⟨σ, eq_of_subset_of_card_le ?_ (by rw [graph_card, hc])⟩
    intro a ha
    apply (mem_graph_iff σ a).mpr
    change c (r.symm (r ⟨a, ha⟩)) = _
    rw [r.symm_apply_apply]
    rfl

theorem target_entry (l : List (Cell n)) (h : l.length = n) :
    constantCoeff (run l.reverse (target K n)) =
      if l.toFinset.image Prod.fst = univ ∧ l.toFinset.image Prod.snd = univ
      then (1 : K) else 0 := by
  have term (σ : Equiv.Perm (Fin n)) :
      constantCoeff (run l.reverse (∏ i, X (i, σ i) : Poly K n)) =
        if l.toFinset = graph σ then 1 else 0 := by
    have he : (∏ j ∈ graph σ, X j : Poly K n) = ∏ i, X (i, σ i) :=
      prod_image (pair_injective σ).injOn
    rw [← he, run_prod _ _ (by rw [List.length_reverse, h, graph_card]), List.toFinset_reverse]
    split <;> simp
  rw [target, run_sum, map_sum]
  simp only [term]
  have hiff := exists_graph_iff l.toFinset (l.toFinset_card_le.trans h.le)
  by_cases hg : ∃ σ, l.toFinset = graph σ
  · obtain ⟨σ,hσ⟩ := hg
    rw [ite_eq_left (hiff.mp ⟨σ,hσ⟩), Fintype.sum_eq_single σ, ite_eq_left hσ]
    exact fun τ hτ => ite_eq_right (fun e => hτ (graph_injective (e.symm.trans hσ)))
  · rw [ite_eq_right (mt hiff.mpr hg)]
    exact sum_eq_zero (fun σ _ => ite_eq_right (fun e => hg ⟨σ,e⟩))

end FullDerivative

variable {K : Type*} [Field K]

theorem target3_entry (a b c : Cell 3) :
    constantCoeff (pderiv a (pderiv b (pderiv c (target K 3)))) =
      if ({a.1,b.1,c.1} : Finset (Fin 3)) = univ ∧
        ({a.2,b.2,c.2} : Finset (Fin 3)) = univ then (1 : K) else 0 := by
  simpa only [List.toFinset_cons, List.toFinset_nil, image_insert, image_empty,
    insert_empty_eq] using!
    FullDerivative.target_entry (K := K) [a,b,c] rfl

theorem target4_entry (a b c d : Cell 4) :
    constantCoeff (pderiv a (pderiv b (pderiv c (pderiv d (target K 4))))) =
      if ({a.1,b.1,c.1,d.1} : Finset (Fin 4)) = univ ∧
        ({a.2,b.2,c.2,d.2} : Finset (Fin 4)) = univ then (1 : K) else 0 := by
  simpa only [List.toFinset_cons, List.toFinset_nil, image_insert, image_empty,
    insert_empty_eq] using!
    FullDerivative.target_entry (K := K) [a,b,c,d] rfl

end PermP4Grassmann
