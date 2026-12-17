module

public import PermR90P5Border.Batch

/-! Generic dimensions witnessed in physical coordinates.  The witnesses may
depend on the chosen batch, while the generic table does not. -/
@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Rank Expansion Finset Module MvPolynomial
variable {K F L : Type*} [Field K] [Field F] [Field L] {n m d : ℕ}

abbrev Slots (n m : ℕ) := Fin m × Fin n × Cell n

def entries (T : Table F n m) (i : Slots n m) := T.L i.1 i.2.1 i.2.2

/-- Any equation on the factors specializes to every assignment over the ground field. -/
def FreeFactors (K : Type*) [Field K] (T : Table F n m) : Prop :=
  ∃ φ : K →+* F, ∀ P : MvPolynomial (Slots n m) K,
    eval₂Hom φ (entries T) P = 0 → ∀ u : Slots n m → K, MvPolynomial.eval u P = 0

theorem free_universal (K : Type*) [Field K] (n m : ℕ) :
    FreeFactors K (universal K n m) := by
  refine ⟨ground K n m, fun P h u => ?_⟩
  let f := algebraMap (ParameterRing K n m) (GenericField K n m)
  let x : Slots n m → ParameterRing K n m := fun i => X (i.1, some i.2)
  have hz : eval₂Hom C x P = 0 := by
    apply IsFractionRing.injective (ParameterRing K n m) (GenericField K n m)
    rw [map_zero, map_eval₂Hom]
    exact h
  let v : Params n m → K := fun i => i.2.elim 0 (fun j => u (i.1,j))
  have e : (MvPolynomial.eval v).comp (eval₂Hom C x) = MvPolynomial.eval u := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [x, v]
  rw [← e, RingHom.comp_apply, hz, map_zero]

theorem free_scale (T : Table F n m) (h : FreeFactors K T)
    (U : Table L n m) (f : Polynomial F →+* L) (hf : Function.Injective f)
    (w : Cell n → ℕ)
    (he : ∀ i j g, U.L i j g = f (Polynomial.C (T.L i j g)) * (f Polynomial.X)^(w g)) :
    FreeFactors K U := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨f.comp (Polynomial.C.comp φ), fun P hP => hφ P ?_⟩
  let y : Slots n m → Polynomial F :=
    fun i => Polynomial.C (entries T i) * Polynomial.X ^ (w i.2.2)
  have hy : eval₂Hom (Polynomial.C.comp φ) y P = 0 := by
    apply hf
    rw [map_eval₂Hom, map_zero]
    have ey : (fun i => f (y i)) = entries U := by
      funext i
      simp only [y, map_mul, map_pow]
      exact (he _ _ _).symm
    rw [ey]
    exact hP
  have e : (Polynomial.evalRingHom (1 : F)).comp (eval₂Hom (Polynomial.C.comp φ) y) =
      eval₂Hom φ (entries T) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [y]
  rw [← e, RingHom.comp_apply, hy, map_zero]

section Minor
variable {α β : Type*} [Fintype α] [DecidableEq α]

set_option maxHeartbeats 1000000 in
theorem free_minor (T : Table F n m) (h : FreeFactors K T)
    (v : α → β → F) (b : α → β) (u : Slots n m → K)
    (P : α → β → MvPolynomial (Slots n m) K)
    (hv : ∀ (φ : K →+* F) a j, eval₂Hom φ (entries T) (P a j) = v a j)
    (hw : ∀ a c, MvPolynomial.eval u (P a (b c)) = if a = c then 1 else 0) :
    LinearIndependent F v := by
  obtain ⟨φ, hφ⟩ := h
  let A := Matrix.of fun a c => P a (b c)
  have hA : (MvPolynomial.eval u).mapMatrix A = 1 := by
    ext a c
    rw [Matrix.one_apply]
    change MvPolynomial.eval u (P a (b c)) = _
    exact hw a c
  let f := eval₂Hom φ (entries T)
  have hn : (f.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    intro hz
    have h0 := hφ A.det hz u
    rw [RingHom.map_det, hA, Matrix.det_one] at h0
    exact one_ne_zero h0
  apply Fintype.linearIndependent_iff.mpr
  intro g hg
  apply Fintype.linearIndependent_iff.mp (Matrix.linearIndependent_rows_of_det_ne_zero hn) g
  funext c
  have h1 := congrFun hg (b c)
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h1 ⊢
  change ∑ a, g a • f (P a (b c)) = 0
  exact (sum_congr rfl (fun a _ => congrArg (g a • ·) (hv φ a (b c)))).trans h1
end Minor

def axisCell (a : Fin n ⊕ Fin n) (i : Fin n) : Cell n :=
  Sum.elim (fun r => (r,i)) (fun c => (i,c)) a

def axisPatch (a : Fin n ⊕ Fin n) (s : Level n d) := s.val.image (axisCell a)

theorem axis_rigid (hd : 2 ≤ d) {a b : Fin n ⊕ Fin n} {s t : Level n d}
    (h : ∀ i ∈ s.val, axisCell a i ∈ axisPatch b t) : a = b ∧ s = t := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
    (show 1 < s.val.card by rw [s.property]; omega)
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp (h i hi)
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp (h j hj)
  have he : a = b := by
    cases a <;> cases b <;> simp [axisCell] at hx hy ⊢ <;> grind
  subst b
  refine ⟨rfl, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ (by rw [s.property,t.property]))⟩
  intro l hl
  obtain ⟨z, hz, hzl⟩ := Finset.mem_image.mp (h l hl)
  have hzl' : z = l := by cases a <;> simp [axisCell] at hzl <;> exact hzl
  exact hzl' ▸ hz

def mask (A : Finset (Cell n)) : Grid n := fun g =>
  if g ∈ A then ⟨1, Nat.succ_lt_succ ((Nat.zero_le _).trans_lt g.1.isLt)⟩ else 0

theorem mask_val (K : Type*) [Field K] (A : Finset (Cell n)) (g : Cell n) :
    ((mask A g).val : K) = if g ∈ A then 1 else 0 := by
  unfold mask
  split <;> simp

theorem subprod_independent (T : Table F n m) (h : FreeFactors K T) (I : Finset (Fin m))
    (hi : I.card ≤ 2*n) (hd : 2 ≤ d) :
    LinearIndependent F (fun a : ↥I × Level n d => subprodVec (T.L a.1.val) a.2.val) := by
  classical
  obtain ⟨e⟩ : Nonempty (↥I ↪ Fin n ⊕ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin]; omega)
  let u : Slots n m → K := fun a => if ha : a.1 ∈ I then
    if a.2.2 = axisCell (e ⟨a.1,ha⟩) a.2.1 then 1 else 0 else 0
  let P := fun (a : ↥I × Level n d) (i : Grid n) =>
    ∏ j ∈ a.2.val, ∑ g, (X (a.1.val,j,g) : MvPolynomial (Slots n m) K) * (i g).val
  apply free_minor T h _ (fun a => mask (axisPatch (e a.1) a.2)) u P
  · intro φ a j
    simp only [P, map_prod, map_sum, map_mul, eval₂Hom_X', map_natCast, entries, subprodVec]
  · rintro ⟨i,s⟩ ⟨l,t⟩
    have hsum (j : Fin n) (b : Grid n) :
        (∑ g, u (i.val,j,g) * (b g).val) = (b (axisCell (e i) j)).val := by
      rw [sum_eq_single_of_mem (axisCell (e i) j) (mem_univ _)]
      · simp [u, i.property]
      · intro g _ hg
        simp [u, i.property, hg]
    simp only [P, map_prod, map_sum, map_mul, eval_X, map_natCast]
    simp only [hsum]
    simp only [mask_val]
    split
    · rename_i he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact prod_eq_one fun j hj => ite_eq_left (mem_image_of_mem (axisCell (e i)) hj)
    · rename_i hn
      by_contra hz
      have hu (j) (hj : j ∈ s.val) : axisCell (e i) j ∈ axisPatch (e l) t := by
        by_contra hn'
        exact hz (prod_eq_zero hj (ite_eq_right hn'))
      obtain ⟨hi',hs⟩ := axis_rigid hd hu
      exact hn (Prod.ext (e.injective hi') hs)

theorem batch_full (T : Table F n m) (h : FreeFactors K T) (I : Finset (Fin m))
    (hi : I.card ≤ 2*n) (hd : 2 ≤ d) :
    finrank F (genericBatch T d I) = I.card * n.choose d := by
  rw [genericBatch, finrank_span_eq_card (subprod_independent T h I hi hd),
    Fintype.card_prod, Fintype.card_coe, level_size]

theorem budget_eq (T : Table F n m) (O : ValuationSubring F) (h : FreeFactors K T)
    (I : Finset (Fin m)) (hi : I.card ≤ 2*n) (hd : 2 ≤ d) :
    loss T O d I + hits T O d I = I.card * n.choose d :=
  (budget _ _ _ _).trans (batch_full T h I hi hd)

theorem slot_independent (T : Table F n m) (h : FreeFactors K T) (I : Finset (Fin m))
    (hi : I.card ≤ n) :
    LinearIndependent F (fun a : ↥I × Fin n => T.L a.1.val a.2) := by
  obtain ⟨e⟩ : Nonempty (↥I ↪ Fin n) := Function.Embedding.nonempty_of_card_le
    (by rwa [Fintype.card_coe, Fintype.card_fin])
  let u : Slots n m → K := fun a => if ha : a.1 ∈ I then
    if (e ⟨a.1,ha⟩,a.2.1) = a.2.2 then 1 else 0 else 0
  apply free_minor T h _ (fun a => (e a.1, a.2)) u (fun a g => X (a.1.val,a.2,g))
  · intro φ a j
    exact eval₂Hom_X' _ _ _
  · rintro ⟨i,s⟩ ⟨l,t⟩
    simp [u, i.property]

end PermR90P5Border.Bridge

