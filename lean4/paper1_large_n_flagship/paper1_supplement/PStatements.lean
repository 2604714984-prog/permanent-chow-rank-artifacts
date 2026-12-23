import PermExit1.TopLevel

/- This file does not change the frozen project. The inputs in the tests below
are sums, products and coordinate partials in the ordinary polynomial ring. -/
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1800
noncomputable section
namespace Paper1Check
open Finset MvPolynomial PermExit1 PermExit1.F4_0 Perm86.TopLevel
open PermExit1.F4_Chi.Kernel
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v} [Fintype ι]

def perm (K : Type u) [Field K] (n : ℕ) : MvPolynomial (Fin n × Fin n) K :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, X (i, σ i)

def prodForm (L : Fin n → (Fin n × Fin n) → K) : MvPolynomial (Fin n × Fin n) K :=
  ∏ t, ∑ g, L t g • X g

def firsts (F : MvPolynomial (Fin n × Fin n) K) :=
  Submodule.span K (Set.range fun g : Fin n × Fin n => pderiv g F)

theorem raw_iff (w : ι → K) (L : ι → Fin n → (Fin n × Fin n) → K) :
    (∑ i, w i • prodForm (L i)) = perm K n ↔ TrueTable w L := by
  unfold TrueTable PermExit1.eval
  rw [← Subtype.coe_inj, Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, term_apply, linear_apply, target_apply, prodForm, perm]

theorem firsts_eq (hn : 1 ≤ n) (F : PermExit1.Hom K n n) :
    (LinearMap.range ((diff hn).flip F)).map
      (homogeneousSubmodule (Cell n) K (n-1)).subtype = firsts F.val := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨c, rfl⟩ := firstSymbol_surj x
    change act (linear K n c).val F.val ∈ firsts F.val
    simp only [linear_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, act_X]
    exact (firsts F.val).sum_mem fun i _ =>
      (firsts F.val).smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine ⟨_, ⟨cellOp K g, rfl⟩, ?_⟩
    exact act_X g F.val

theorem cover_iff (L : ι → Fin n → (Fin n × Fin n) → K) (hn : 1 ≤ n) :
    firsts (perm K n) ≤ ∑ i, firsts (prodForm (L i)) ↔ T0 L hn := by
  unfold T0
  rw [← Submodule.map_le_map_iff_of_injective
    (Submodule.injective_subtype (homogeneousSubmodule (Cell n) K (n-1)))]
  simp only [sum_spaces, Submodule.map_iSup, firsts_eq]
  rfl

theorem thresholds :
    16 ≤ N_T.{u} ∧ N_T.{u} ≤ N_M.{u} ∧ N_W.{u} = N_M.{u} := by
  obtain ⟨data⟩ := (N_T_spec.{u}.2 N_T.{u} le_rfl).2.1
  have h : Perm86.P2.Ground.start.{u} ≤ N_T.{u} := data.large
  exact ⟨(le_max_left 16 _).trans h, le_max_left _ _, rfl⟩

theorem no_eleven :
    ¬ N_M.{u} ≤ 11 ∧ ¬ N_W.{u} ≤ 11 ∧ ¬ N_T.{u} ≤ 11 := by
  have h := thresholds.{u}
  omega

theorem rank_statement [CharZero K] (hn : N_M.{u} ≤ n) :
    (∃ (w : Fin (2^(n-1)) → K) (L : Fin (2^(n-1)) → Fin n → (Fin n × Fin n) → K),
      (∑ i, w i • prodForm (L i)) = perm K n) ∧
    ∀ (m : ℕ) (w : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K),
      (∑ i, w i • prodForm (L i)) = perm K n → 2^(n-1) ≤ m := by
  obtain ⟨⟨a,ha⟩,lb⟩ := Main_M K n hn
  exact ⟨⟨a.w, a.L, (raw_iff _ _).mpr ha⟩,
    fun m w L h => lb m ⟨w,L⟩ ((raw_iff w L).mp h)⟩

theorem cover_statement [CharZero K] (L : ι → Fin n → (Fin n × Fin n) → K)
    (hn : N_T.{u} ≤ n)
    (h : firsts (perm K n) ≤ ∑ i, firsts (prodForm (L i))) :
    2^(n-1) ≤ Fintype.card ι ∧ (Fintype.card ι = 2^(n-1) →
      (∀ i, prodForm (L i) ≠ 0) ∧ Complete L univ ∧ Delta L = n-1 ∧ delta L = n-1) := by
  obtain ⟨a,b⟩ := Main_T K n ι L hn ((cover_iff L _).mp h)
  refine ⟨a,fun he => ⟨fun i hi => (b he).1 i ?_, (b he).2⟩⟩
  exact Subtype.ext hi

theorem weights_statement [CharZero K] (w : ι → K) (L : ι → Fin n → (Fin n × Fin n) → K)
    (hn : N_W.{u} ≤ n) (len : Fintype.card ι = 2^(n-1))
    (h : (∑ i, w i • prodForm (L i)) = perm K n) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      ((2^(n-1) : ℕ) : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
        ∏ a, rowSign K (c.s i) a :=
  Main_W K n ι w L hn len ((raw_iff w L).mp h)

/- The normalization need not be the one chosen by Main_W. -/
theorem any_coordinates [CharZero K] (w : ι → K) (L : ι → Parent K n)
    (n3 : 3 ≤ n) (h : (∑ i, w i • prodForm (L i)) = perm K n)
    (c : LineData L univ) (hc : Function.Bijective c.s) (i : (univ : Finset ι)) :
    (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
      ∏ a, rowSign K (c.s i) a := by
  let e := Equiv.ofBijective c.s hc
  let v := fun s => w (e.symm s) * (c.ρ (e.symm s) : K)
  have hv : ∑ s, v s • signTerm s c.d c.o = target K n := by
    rw [← Equiv.sum_comp e]
    have hi (j : (univ : Finset ι)) :
        v (e j) • signTerm (e j) c.d c.o = w j • term (L j) := by
      rw [c.eq]
      simp only [v,e.symm_apply_apply,mul_smul]
      rfl
    simp_rw [hi]
    rw [← sum_subtype univ (fun j => Iff.rfl) (fun j => w j • term (L j))]
    exact (raw_iff w L).mp h
  have hw := (PermExit1.F4_Chi.Char.weight n3 c.d v c.o).mp hv (e i)
  unfold v at hw
  rw [e.symm_apply_apply,← mul_assoc] at hw
  exact hw

theorem fixed_family_unique [CharZero K] (w w' : ι → K) (L : ι → Parent K n)
    (hn : N_W.{u} ≤ n) (len : Fintype.card ι = 2^(n-1))
    (h : (∑ i, w i • prodForm (L i)) = perm K n)
    (h' : (∑ i, w' i • prodForm (L i)) = perm K n) : w = w' := by
  obtain ⟨c,hc,hw⟩ := weights_statement w L hn len h
  have n3 := N_W_spec.{u}.1.trans hn
  have nz := mul_ne_zero (PermExit1.F4_Chi.G_ne K n)
    (prod_ne_zero_iff.mpr (fun a _ => (c.d a).ne_zero) : (∏ a, (c.d a : K)) ≠ 0)
  funext i
  let j : (univ : Finset ι) := ⟨i,mem_univ _⟩
  have he := (hw j).trans (any_coordinates w' L n3 h' c hc j).symm
  exact mul_left_cancel₀ nz (mul_right_cancel₀ (c.ρ j).ne_zero he)

/- Check the short implication in the manuscript's section 17 separately.
   Neither Main_M nor Main_W occurs in this proof. -/
theorem scalar_from_cover [CharZero K] (hn : N_T.{u} ≤ n) :
    (∃ (w : Fin (2^(n-1)) → K) (L : Fin (2^(n-1)) → Fin n → (Fin n × Fin n) → K),
      (∑ i, w i • prodForm (L i)) = perm K n) ∧
    ∀ (w : ι → K) (L : ι → Fin n → (Fin n × Fin n) → K),
      (∑ i, w i • prodForm (L i)) = perm K n →
      2^(n-1) ≤ Fintype.card ι ∧ (Fintype.card ι = 2^(n-1) →
        ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
        ((2^(n-1) : ℕ) : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) =
          ∏ a, rowSign K (c.s i) a) := by
  have n3 := N_T_spec.{u}.1.trans hn
  obtain ⟨a,ha⟩ := glynn_upper K n ((show 2 ≤ 3 by decide).trans n3)
  refine ⟨⟨a.w, a.L, (raw_iff _ _).mpr ha⟩, ?_⟩
  intro w L hw
  have h := Perm86.Merge.derivativeCover ((raw_iff w L).mp hw) (T_degree n hn)
  obtain ⟨lb,eq⟩ := Main_T K n ι L hn h
  refine ⟨lb,fun len => ?_⟩
  obtain ⟨c,hc⟩ := (eq len).2.1
  exact ⟨c,hc,any_coordinates w L n3 hw c hc⟩

#print axioms raw_iff
#print axioms cover_iff
#print axioms no_eleven
#print axioms rank_statement
#print axioms weights_statement
#print axioms cover_statement
#print axioms any_coordinates
#print axioms fixed_family_unique
#print axioms scalar_from_cover
end Paper1Check
