module
public import PermPaper4Barriers.SmithPhysical

noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace PermPaper4Barriers.CurveA
open Smith
@[expose] public section

abbrev Form (n : ℕ) (K : Type) [Field K] := MvPolynomial (Fin n × Fin n) K

variable {n : ℕ} (K : Type) [Field K]

def cross (i j k a b c : Fin n) : Form n K :=
  X (i,a)*X (j,b)*X (k,c) + X (i,a)*X (k,b)*X (j,c) +
  X (j,a)*X (i,b)*X (k,c) + X (k,a)*X (i,b)*X (j,c) +
  X (j,a)*X (k,b)*X (i,c) + X (k,a)*X (j,b)*X (i,c)

def extract (n : ℕ) : Form n K →ₗ[K] (Mono n 3 → K) where
  toFun f a := f.coeff a.val
  map_add' f g := by funext; simp
  map_smul' t f := by funext; simp

def target (n : ℕ) : Submodule K (Form n K) :=
  homogeneousSubmodule (Cell n) K 3 ⊓
    (derivativeSpace 3 (Band.permanent K n)).comap (extract K n)

/-- A degree-three matching in rows r and columns t. -/
def exponent (r t : Fin 3 ↪ Fin n) (σ : Equiv.Perm (Fin 3)) : Cell n →₀ ℕ :=
  ∑ x, Finsupp.single (r x,t (σ x)) 1

def rowSet (r : Fin 3 ↪ Fin n) : Side n 3 :=
  ⟨univ.map r,mem_powersetCard.mpr ⟨subset_univ _,by simp⟩⟩

theorem extend (r t : Fin 3 ↪ Fin n) (σ : Equiv.Perm (Fin 3)) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, p (r i) = t (σ i)) ∧
      word (rowSet r).val p = exponent r t σ ∧
      (rowSet r).val.map p.toEmbedding = (rowSet t).val := by
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair r (t ∘ σ) r.injective
    (t.injective.comp σ.injective)
  refine ⟨p,hp,?_,?_⟩
  · simp [word,rowSet,exponent,hp]
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨_,hx,rfl⟩ := mem_map.mp hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨σ i,mem_univ _,(hp i).symm⟩
  rw [card_map,side_card,side_card]

theorem exponent_injective (r t : Fin 3 ↪ Fin n) : Function.Injective (exponent r t) := by
  intro σ τ h
  obtain ⟨p,hp,ep,_⟩ := extend r t σ
  obtain ⟨q,hq,eq,_⟩ := extend r t τ
  have h' := (recover_word (ep.trans (h.trans eq.symm))).2.1
  apply Equiv.ext
  intro i
  apply t.injective
  rw [← hp,← hq]
  exact h' _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem supports (r t : Fin 3 ↪ Fin n) (d : Mono n 3) :
    d ∈ (minors n 3).supp (rowSet r,rowSet t) ↔ ∃ σ, exponent r t σ = d.val := by
  constructor
  · rintro ⟨p,he,hp⟩
    have ht (i : Fin 3) : ∃ j, t j = p (r i) := by
      have hm : p (r i) ∈ (rowSet t).val := by
        rw [← show (rowSet r).val.map p.toEmbedding = (rowSet t).val from hp]
        exact mem_map.mpr ⟨r i,mem_map.mpr ⟨i,mem_univ _,rfl⟩,rfl⟩
      obtain ⟨j,_,hj⟩ := mem_map.mp hm
      exact ⟨j,hj⟩
    choose f hf using ht
    have hi : Function.Injective f := by
      intro i j h
      exact r.injective (p.injective (by rw [← hf i,← hf j,h]))
    refine ⟨Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩,?_⟩
    rw [← he]
    change (∑ i, Finsupp.single (r i,t (f i)) 1) = _
    simp [word,rowSet,hf]
  rintro ⟨σ,hσ⟩
  obtain ⟨p,_,he,hp⟩ := extend r t σ
  exact ⟨p,he.trans hσ,hp⟩

def subperm (r t : Fin 3 ↪ Fin n) : Form n K :=
  ∑ σ : Equiv.Perm (Fin 3), monomial (exponent r t σ) 1

theorem subperm_target (r t : Fin 3 ↪ Fin n) : subperm K r t ∈ target K n := by
  constructor
  · change (subperm K r t).IsHomogeneous 3
    unfold subperm
    apply IsHomogeneous.sum
    intro σ _
    exact isHomogeneous_monomial _ (by simp [exponent])
  change extract K n (subperm K r t) ∈ derivativeSpace 3 (Band.permanent K n)
  rw [permanent_space]
  apply Submodule.subset_span
  refine ⟨(rowSet r,rowSet t),?_⟩
  funext d
  change (minors n 3).indicator K _ d = (subperm K r t).coeff d.val
  rw [Blocks.indicator,subperm,coeff_sum]
  by_cases h : d ∈ (minors n 3).supp (rowSet r,rowSet t)
  · rw [ite_eq_left h]
    obtain ⟨σ,hσ⟩ := (supports _ _ _).mp h
    rw [sum_eq_single_of_mem σ (mem_univ _)]
    · rw [coeff_monomial,ite_eq_left hσ]
    intro τ _ ht
    rw [coeff_monomial,ite_eq_right (fun h => ht (exponent_injective r t (h.trans hσ.symm)))]
  rw [ite_eq_right h]
  symm
  apply sum_eq_zero
  intro σ _
  rw [coeff_monomial,ite_eq_right (fun hs => h ((supports _ _ _).mpr ⟨σ,hs⟩))]

def tripleEmbedding (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Fin 3 ↪ Fin n where
  toFun := ![i,j,k]
  inj' := by
    simp [Function.Injective,Fin.forall_fin_succ,hij,hik,hjk,Ne.symm hij,Ne.symm hik,Ne.symm hjk]

theorem perms :
    (univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
        Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_univ,Fintype.card_perm,Fintype.card_fin]
  decide

theorem monomial_three (r t : Fin 3 ↪ Fin n) (σ : Equiv.Perm (Fin 3)) :
    (monomial (exponent r t σ) 1 : Form n K) =
      X (r 0,t (σ 0)) * X (r 1,t (σ 1)) * X (r 2,t (σ 2)) := by
  rw [exponent,Fin.sum_univ_three]
  change _ =
    monomial (Finsupp.single (r 0,t (σ 0)) 1) 1 *
    monomial (Finsupp.single (r 1,t (σ 1)) 1) 1 *
    monomial (Finsupp.single (r 2,t (σ 2)) 1) 1
  rw [monomial_mul_monomial,monomial_mul_monomial,one_mul,one_mul]

theorem cross_target {i j k a b c : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : cross K i j k a b c ∈ target K n := by
  convert subperm_target K (tripleEmbedding i j k hij hik hjk) (tripleEmbedding a b c hab hac hbc) using 1
  rw [subperm,perms,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton]
  simp [monomial_three,cross,tripleEmbedding,Equiv.swap_apply_def]
  ring

theorem support_matching {v : Mono n 3 → K}
    (hv : v ∈ (minors n 3).space K) (d : Mono n 3) (hd : v d ≠ 0) :
    ∃ s : Side n 3, ∃ p : Equiv.Perm (Fin n), word s.val p = d.val := by
  by_contra h
  apply hd
  clear hd
  unfold Blocks.space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u,rfl⟩ := hv
    apply ite_eq_right
    rintro ⟨p,hp,_⟩
    exact h ⟨u.1,p,hp⟩
  | zero => rfl
  | add v w _ _ hv hw => rw [Pi.add_apply,hv,hw,add_zero]
  | smul a v _ hv => rw [Pi.smul_apply,hv,smul_zero]

/-- Every monomial in a homogeneous target vector has three distinct physical rows.
Consequently the whole target vanishes on any two-row coordinate subspace. -/
theorem two_row_vanish {i j : Fin n} (hij : i ≠ j) (x : Cell n → K)
    (hx : ∀ r t, r ≠ i → r ≠ j → x (r,t) = 0)
    {f : Form n K} (hf : f ∈ target K n) : eval x f = 0 := by
  have hh : f.IsHomogeneous 3 := hf.1
  have hc : extract K n f ∈ derivativeSpace 3 (Band.permanent K n) := hf.2
  rw [permanent_space] at hc
  rw [f.as_sum,map_sum]
  apply sum_eq_zero
  intro d hd
  have hdeg : d.degree = 3 := by
    by_contra hn
    exact (mem_support_iff.mp hd) (hh.coeff_eq_zero hn)
  obtain ⟨s,p,hp⟩ := support_matching K hc ⟨d,hdeg⟩ (mem_support_iff.mp hd)
  have hs : ({i,j} : Finset (Fin n)).card < s.val.card := by
    rw [side_card]
    simp [hij]
  obtain ⟨r,hr,hr'⟩ := exists_mem_notMem_of_card_lt_card hs
  simp only [mem_insert,mem_singleton,not_or] at hr'
  have hz : eval x (∏ r ∈ s.val, (X (r,p r) : Form n K)) = 0 := by
    rw [map_prod]
    apply prod_eq_zero hr
    rw [eval_X,hx r _ hr'.1 hr'.2]
  change word s.val p = d at hp
  rw [matching_product,hp] at hz
  rw [← mul_one (f.coeff d),← C_mul_monomial,map_mul,hz,mul_zero]

theorem target_vanish_embedding {i j : Fin n} (hij : i ≠ j) (cols : Fin 3 ↪ Fin n)
    {f : Form n K} (hf : f ∈ target K n) :
    MvPolynomial.eval (fun p : Fin n × Fin n =>
      if p = (i,cols 0) ∨ p = (i,cols 1) ∨ p = (j,cols 2) then 1 else 0) f = 0 := by
  apply two_row_vanish K hij _ _ hf
  intro r t hi hj
  simp [hi,hj]

theorem target_vanish {i j a b c : Fin n} (hij : i ≠ j) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) {f : Form n K} (hf : f ∈ target K n) :
    MvPolynomial.eval (fun p : Fin n × Fin n =>
      if p = (i,a) ∨ p = (i,b) ∨ p = (j,c) then 1 else 0) f = 0 :=
  target_vanish_embedding K hij (tripleEmbedding a b c hab hac hbc) hf

end
end PermPaper4Barriers.CurveA
