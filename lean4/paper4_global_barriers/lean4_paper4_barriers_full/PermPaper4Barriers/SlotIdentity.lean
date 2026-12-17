module
public import PermPaper4Barriers.SlotBatch

noncomputable section
open Finset MvPolynomial Module
open scoped Classical
namespace PermPaper4Barriers.Slot
open Grad
@[expose] public section

variable {K I σ ι : Type} [Field K] [Fintype I] [Fintype σ] [DecidableEq ι] [Fintype ι]
  {n : ℕ} (e : LinearMap.range (gradient I K n) ≃ₗ[K] (σ → K))

def spread (n : ℕ) (a : ι →₀ ℕ) : (ι × Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun p => a p.1)

omit [DecidableEq ι] in
theorem spread_at (a : ι →₀ ℕ) (p : ι × Fin n) : spread n a p = a p.1 := rfl

omit [DecidableEq ι] in
theorem spread_le (hn : 2 ≤ n) (a b : ι →₀ ℕ) :
    spread n a ≤ spread n b ↔ a ≤ b :=
  ⟨fun h i => h (i,⟨0,by omega⟩),fun h x => h x.1⟩

abbrev Poly (ι : Type) (n : ℕ) (I K : Type) [Field K] := MvPolynomial ((ι × Fin n) × I) K

def input (u : Inputs ι n I K) (x : (ι × Fin n) × I) := unpack u x.1 x.2

variable [CharZero K]

def residualAt (P : σ → K) (j : σ) : Poly ι n I K :=
  (∑ i : ι, rename (fun z => ((i,z.1),z.2)) (slotPoly e j)) - C (P j)


omit [Fintype σ] [DecidableEq ι] in
theorem residual_eval (P : σ → K) (j : σ) (u : Inputs ι n I K) :
    eval (input u) (residualAt e P j) = (∑ i, node e (u i) j) - P j := by
  simp only [residualAt,map_sub,eval_C,map_sum,eval_rename]
  exact congrArg (· - P j) (sum_congr rfl fun i _ => slot_eval e j (u i))

omit [Fintype σ] [Fintype ι] [CharZero K] [DecidableEq ι] in
theorem dilate (u : Inputs ι n I K) (v : ι × Fin n → K) (i : ι) (j : σ) :
    node e (fun t => u i t * v (i,t.1)) j = node e (u i) j * ∏ k, v (i,k) := by
  have ht : splitForm (fun t => u i t * v (i,t.1)) = (∏ k, v (i,k)) • splitForm (u i) := by
    apply Subtype.ext
    change (∏ k, linear (fun a => u i (k,a) * v (i,k))) =
      (∏ k, v (i,k)) • (∏ k, linear (fun a => u i (k,a)))
    rw [smul_eq_C_mul,map_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro k _
    simp [linear,map_mul,mul_sum,mul_left_comm,mul_comm]
  simp [node,ht,mul_comm]

omit [Fintype σ] in
theorem expanded (P : σ → K) (j : σ) (u : Inputs ι n I K) :
    expand (unpack u) (residualAt e P j) =
      (∑ i, monomial (spread n (Finsupp.single i 1)) (node e (u i) j)) - C (P j) := by
  apply MvPolynomial.funext
  intro v
  rw [expand_eval]
  change eval (input fun i t => u i t * v (i,t.1)) (residualAt e P j) = _
  rw [residual_eval e P j (fun i t => u i t * v (i,t.1)),map_sub,eval_C,map_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [dilate,eval_monomial,Finsupp.prod_fintype _ _ (by simp),Fintype.prod_prod_type]
  simp [spread_at,Finsupp.single_apply,apply_ite]

omit [Fintype σ] in
theorem local_terms (hn : 2 ≤ n) (P : σ → K) (j : σ) (Q : Poly ι n I K)
    (u : Inputs ι n I K) (a : ι →₀ ℕ) :
    piece (residualAt e P j * Q) (spread n a) u =
    (∑ i ∈ a.support, node e (u i) j * piece Q (spread n (a - Finsupp.single i 1)) u)
      - P j * piece Q (spread n a) u := by
  have hg (i : ι) : (spread n (Finsupp.single i 1) ≤ spread n a) ↔ i ∈ a.support := by
    rw [spread_le hn,Finsupp.single_le_iff,Finsupp.mem_support_iff,Nat.one_le_iff_ne_zero]
  have hd (b : ι →₀ ℕ) : spread n a - spread n b = spread n (a-b) := by ext; rfl
  simp only [piece,map_mul,expanded,sub_mul,sum_mul,coeff_sub,coeff_sum,coeff_monomial_mul',
    hg,hd,coeff_C_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

def holds (P : σ → K) (Q : σ → Poly ι n I K) (u : Inputs ι n I K) : Prop :=
  ∑ j, ((∑ i, node e (u i) j) - P j) * eval (input u) (Q j) = 1

omit [DecidableEq ι] in
theorem everywhere {U : Set (((ι × Fin n) × I) → K)} (hu : ZariskiOpen U)
    (hne : U.Nonempty) (P : σ → K) (Q : σ → Poly ι n I K)
    (hh : ∀ u, input u ∈ U → holds e P Q u) :
    (∑ j, residualAt e P j * Q j) = 1 := by
  obtain ⟨g,hg,hU⟩ := principal_inside hu hne
  let H := ∑ j, residualAt e P j * Q j
  have he : ∀ v, eval v g ≠ 0 → eval v H = 1 := by
    intro v hv
    let u : Inputs ι n I K := fun i t => v ((i,t.1),t.2)
    have hx : input u = v := rfl
    rw [← hx]
    simpa only [H,map_sum,map_mul,residual_eval,holds] using hh u (hx ▸ hU v hv)
  have hz := open_identity X g hg H (by simpa using he)
  exact MvPolynomial.funext fun v => by simpa [H] using hz v

variable [Nonempty I]

theorem balanced (hn : 2 ≤ n) (P : σ → K) (Q : σ → Poly ι n I K)
    (h : (∑ j, residualAt e P j * Q j) = 1) :
    ∃ c : (ι →₀ ℕ) → K, (∀ a, (∀ i, a i ≤ 2) →
      c a = (∑ i ∈ a.support, c (a - Finsupp.single i 1)) - (if 0 = a then 1 else 0)) ∧
      ∀ a, c a ≠ 0 → ∃ j u, piece (Q j) (spread n a) u ≠ 0 := by
  obtain ⟨E,hE,hs⟩ := many e hn P (univ : Finset ι)
  let c := fun a => ∑ j, P j * E (piece (Q j) (spread n a))
  refine ⟨c,fun a ha => ?_,?_⟩
  · have hz : (0 = spread n a) ↔ 0 = a := by
      constructor
      · intro h
        ext i
        exact congrArg (fun f : ι × Fin n →₀ ℕ => f (i,⟨0,by omega⟩)) h
      rintro rfl; ext; rfl
    have he : (∑ j, ((∑ i ∈ a.support, fun u : Inputs ι n I K =>
        node e (u i) j * piece (Q j) (spread n (a - Finsupp.single i 1)) u) -
        P j • piece (Q j) (spread n a))) =
        if 0 = a then (1 : Inputs ι n I K → K) else 0 := by
      funext u
      have ht := congrArg (fun p => piece p (spread n a) u) h
      simp only [piece,map_sum,coeff_sum,map_one,coeff_one,hz] at ht
      simp only [Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      simp_rw [← local_terms e hn]
      split <;> rename_i e0 <;> simpa only [piece,e0,↓reduceIte,Pi.zero_apply,Pi.one_apply] using ht
    have hf (j) (i) (hi : i ∈ a.support) :
        E (fun u => node e (u i) j * piece (Q j) (spread n (a - Finsupp.single i 1)) u) =
        P j * E (piece (Q j) (spread n (a - Finsupp.single i 1))) := by
      have := Finsupp.mem_support_iff.mp hi
      have := ha i
      rcases show a i = 1 ∨ a i = 2 by omega with hi'|hi'
      · exact hs i (mem_univ _) j ∅ (Or.inl rfl) _ fun u => part _ _ u i _ (by simp [spread_at,hi'])
      · exact hs i (mem_univ _) j univ (Or.inr rfl) _ fun u => part _ _ u i _ (by simp [spread_at,hi'])
    have hm := congrArg E he
    simp only [map_sum,map_sub,map_smul,smul_eq_mul,apply_ite E,hE,map_zero,sum_sub_distrib] at hm
    rw [sum_comm] at hm
    have hp : (∑ i ∈ a.support, c (a - Finsupp.single i 1)) - c a = (if 0 = a then 1 else 0) := by
      refine Eq.trans ?_ hm
      congr 1
      exact sum_congr rfl fun i hi => sum_congr rfl fun j _ => (hf j i hi).symm
    rw [← hp]; ring
  · intro a ha
    by_contra! hz
    have hf (j) : piece (Q j) (spread n a) = 0 := funext (hz j)
    exact ha (by simp [c,hf])

omit [Fintype ι] [CharZero K] in
theorem negative (c : (ι →₀ ℕ) → K)
    (hc : ∀ a, (∀ i, a i ≤ 2) →
      c a = (∑ i ∈ a.support, c (a - Finsupp.single i 1)) - (if 0 = a then 1 else 0))
    (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ 2) : ∃ d : ℕ, 0 < d ∧ c a = -(d : K) := by
  induction a using WellFounded.induction (measure (fun a : ι →₀ ℕ => a.degree)).wf with
  | h a ih =>
    rw [hc a ha]
    by_cases hz : 0 = a
    · subst a; exact ⟨1,by decide, by simp⟩
    have hh (i : ι) (hi : i ∈ a.support) :
        ∃ d : ℕ, 0 < d ∧ c (a - Finsupp.single i 1) = -(d : K) := by
      have hs : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi))
      apply ih
      · change (a - Finsupp.single i 1).degree < a.degree
        have e := congrArg Finsupp.degree (tsub_add_cancel_of_le hs)
        rw [map_add,Finsupp.degree_single] at e
        omega
      · exact fun j => (tsub_le_self : a - Finsupp.single i 1 ≤ a) j |>.trans (ha j)
    choose! d hd hd' using hh
    refine ⟨∑ i ∈ a.support, d i,sum_pos hd (Finsupp.support_nonempty_iff.mpr (Ne.symm hz)),?_⟩
    rw [sum_congr rfl hd',ite_eq_right hz,sub_zero,sum_neg_distrib,Nat.cast_sum]

theorem named_slots (hn : 2 ≤ n)
    {U : Set (((ι × Fin n) × I) → K)} (hu : ZariskiOpen U) (hne : U.Nonempty)
    (P : Forms I K n) (Q : σ → Poly ι n I K)
    (hh : ∀ u, input u ∈ U → holds e (coords e P) Q u) :
    (∀ a : ι →₀ ℕ, (∀ i, a i ≤ 2) → ∃ j, block (Q j) (spread n a) ≠ 0) ∧
    2 * n * Fintype.card ι ≤ univ.sup (fun j => (Q j).totalDegree) := by
  obtain ⟨c,hc,h⟩ := balanced e hn _ Q (everywhere e hu hne _ Q hh)
  have nz (a : ι →₀ ℕ) (ha : ∀ i, a i ≤ 2) : c a ≠ 0 := by
    obtain ⟨d,hd,he⟩ := negative c hc a ha
    exact he.trans_ne (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne'))
  constructor
  · intro a ha
    obtain ⟨j,u,hj⟩ := h a (nz a ha)
    refine ⟨j,fun he => hj ?_⟩
    rw [piece,← block_eval,he,map_zero]
  let a : ι →₀ ℕ := boxIndex 2 (fun _ => ⟨2,by decide⟩)
  obtain ⟨j,u,hj⟩ := h a (nz a (fun _ => le_rfl))
  have hd := le_totalDegree (mem_support_iff.mpr hj)
  rw [Finsupp.sum_fintype _ _ (by simp)] at hd
  change (∑ _ : ι × Fin n, (2 : ℕ)) ≤ (expand (unpack u) (Q j)).totalDegree at hd
  simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,smul_eq_mul] at hd
  rw [show 2 * n * Fintype.card ι = Fintype.card ι * n * 2 by ring]
  exact hd.trans ((degree_expand ..).trans (le_sup (f := fun j => (Q j).totalDegree) (mem_univ j)))

def namedSupport (Q : σ → Poly ι n I K) :=
  univ.biUnion fun j => (graded (Q j)).support

/-- In named factor coordinates of the actual permanent, the top balanced
coefficient is forced. The same argument gives all three choices per parent. -/
theorem permanent (m : ℕ) (hn : 2 ≤ n)
    (E : LinearMap.range (gradient (Fin n × Fin n) K n) ≃ₗ[K] (σ → K))
    {U : Set (((Fin m × Fin n) × (Fin n × Fin n)) → K)}
    (hu : ZariskiOpen U) (hne : U.Nonempty)
    (Q : σ → Poly (Fin m) n (Fin n × Fin n) K)
    (hh : ∀ u, input u ∈ U → holds E (coords E (target K n)) Q u) :
    spread n (boxIndex 2 (fun _ => ⟨2,by decide⟩ : Fin m → Fin 3)) ∈ namedSupport Q ∧
    3^m ≤ (namedSupport Q).card ∧
    2*n*m ≤ univ.sup (fun j => (Q j).totalDegree) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨h,hdeg⟩ := named_slots E hn hu hne (target K n) Q hh
  let g := fun a : Fin m → Fin 3 => spread n (boxIndex 2 a)
  have hmem (a : Fin m → Fin 3) : g a ∈ namedSupport Q := by
    obtain ⟨j,hj⟩ := h (boxIndex 2 a) (fun i => Nat.le_of_lt_succ (a i).isLt)
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_support_iff.mpr hj⟩
  have hi : Function.Injective g := by
    intro a b h
    funext i
    exact Fin.ext (congrArg (fun t : (Fin m × Fin n) →₀ ℕ => t (i,⟨0,by omega⟩)) h)
  refine ⟨hmem _,?_,by simpa using hdeg⟩
  simpa using card_le_card_of_injOn g (s := univ) (t := namedSupport Q)
    (fun a _ => hmem a) hi.injOn

end
end PermPaper4Barriers.Slot
