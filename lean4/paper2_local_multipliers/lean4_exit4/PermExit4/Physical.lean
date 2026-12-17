module
public import PermExit4.TorusHull

@[expose] public section
noncomputable section
open Finset Module
namespace PermExit4
variable {K : Type*} [Field K] {n m : ℕ}
open Function

open MvPolynomial
abbrev Grid (n : ℕ) := Fin n × Fin n

def cells (q : Index n) (i : Fin n) : Grid n := (q.1 i, q.2 i)

def degreeOf (w : Fin n → Grid n) := ∑ i, Finsupp.single (w i) (1 : ℕ)

def coefficients (p : MvPolynomial (Grid n) K) : Coeff K n :=
  fun q => p.coeff (degreeOf (cells q))

theorem word_monomial (w : Fin n → Grid n) :
    word K w = monomial (degreeOf w) (1 : K) := by
  rw [degreeOf,monomial_sum_one]
  rfl

theorem support_degree (w : Fin n → Grid n) (a : Grid n) :
    degreeOf w a ≠ 0 ↔ ∃ i, w i = a := by
  simp [degreeOf,Finsupp.single_apply]

def graph (e : Equiv.Perm (Fin n)) (i : Fin n) : Grid n := (e i,i)

theorem graph_match {q : Index n} {e : Equiv.Perm (Fin n)}
    (h : degreeOf (graph e) = degreeOf (cells q)) :
    matching q ∧ ∀ i, e (q.2 i) = q.1 i := by
  have hv (a) : (∃ i, graph e i = a) ↔ ∃ i, cells q i = a := by
    rw [← support_degree, ← support_degree, h]
  have he (i) : e (q.2 i) = q.1 i := by
    obtain ⟨j,hj⟩ := (hv _).mpr ⟨i,rfl⟩
    have eq := congrArg Prod.snd hj
    change j = q.2 i at eq
    exact eq ▸ (show e j = q.1 i from congrArg Prod.fst hj)
  have hs : Surjective q.2 := by
    intro i
    obtain ⟨j,hj⟩ := (hv _).mp ⟨i,rfl⟩
    exact ⟨j,congrArg Prod.snd hj⟩
  have hb := (Fintype.bijective_iff_surjective_and_card q.2).mpr ⟨hs,rfl⟩
  have h1 : q.1 = e ∘ q.2 := funext fun i => (he i).symm
  exact ⟨⟨h1.symm ▸ e.bijective.comp hb,hb⟩,he⟩

theorem physical_target : coefficients (permanent K n) = target K n := by
  classical
  funext q
  rw [coefficients,permanent,coeff_sum]
  simp only [word_monomial,coeff_monomial]
  change (∑ e : Equiv.Perm (Fin n), if degreeOf (graph e) = degreeOf (cells q)
    then (1 : K) else 0) = _
  by_cases h : matching q
  · let e := (Equiv.ofBijective _ h.2).symm.trans (Equiv.ofBijective _ h.1)
    have eg (i) : e (q.2 i) = q.1 i :=
      congrArg (Equiv.ofBijective _ h.1) ((Equiv.ofBijective _ h.2).symm_apply_apply i)
    have hd : degreeOf (graph e) = degreeOf (cells q) := by
      unfold degreeOf
      rw [← h.2.sum_comp (fun i => Finsupp.single (graph e i) (1 : ℕ))]
      simp [cells,graph,eg]
    rw [sum_eq_single e]
    · simp [hd,target,h]
    · intro d _ hn
      apply ite_eq_right
      intro h'
      exfalso
      apply hn
      ext i
      obtain ⟨j,rfl⟩ := h.2.surjective i
      rw [eg,(graph_match h').2]
    · simp
  · rw [target,ite_eq_right h]
    exact sum_eq_zero fun e _ => ite_eq_right fun h' => h (graph_match h').1

def dilate (x : Torus K n) (a : Grid n) : K := ↑(x.1 a.1) * ↑(x.2 a.2)

def scaleSlots (x : Torus K n) (s : Slots K (Grid n) n) : Slots K (Grid n) n :=
  fun i j => dilate x j * s i j

theorem physical_scaling (x : Torus K n) (s : Slots K (Grid n) n) (l : K) :
    coefficients (l • ordinary (scaleSlots x s)) = scaleWord (coefficients (ordinary s)) x l := by
  funext q
  simp only [coefficients, scaleWord, expand_ordinary, coeff_smul,coeff_sum,smul_eq_mul,
    mul_sum,sum_mul,word_monomial,coeff_monomial]
  refine sum_congr rfl fun w _ => ?_
  split
  · rename_i h
    have eq : word K w = word K (cells q) := by rw [word_monomial,word_monomial,h]
    have hv := congrArg (MvPolynomial.eval (dilate x)) eq
    simp only [word,map_prod,eval_X] at hv
    simp only [scaleSlots, prod_mul_distrib, hv]
    simp [dilate,cells,prod_mul_distrib]
    ring
  · simp

end PermExit4

