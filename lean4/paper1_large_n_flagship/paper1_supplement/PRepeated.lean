import PermExit1.F4Ranks
import PermExit1.OrdinarySquare

/-! Repeated-cell construction for the failure of ordinary recovery at
the top. A permutation and a deleted row specify the marked cell and
one matching on its complementary board. The repeated row may be
chosen separately in each such matching. -/
noncomputable section
namespace Paper1.Repeated
open PermExit1 Finset MvPolynomial Module
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v} [Fintype ι]
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800

abbrev Jobs (n : ℕ) := Equiv.Perm (Fin n) × Fin n
abbrev Pick (n : ℕ) := (q : Jobs n) → {b : Fin n // b ≠ q.2}

def pick (hn : 2 ≤ n) : Pick n := fun q =>
  if h : q.2.val = 0 then ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp at this; omega⟩
  else ⟨⟨0,by omega⟩,by intro he; exact h (congrArg Fin.val he.symm)⟩

def atRow (σ : Equiv.Perm (Fin n)) (a : Fin n) : Cell n := (a,σ a)
def mark (q : Jobs n) := atRow q.1 q.2
def twice (r : Pick n) (q : Jobs n) := atRow q.1 (r q).val
def edges (r : Pick n) (q : Jobs n) (a : Fin n) :=
  if a = q.2 then twice r q else atRow q.1 a

def cells (K : Type u) [Field K] (f : Fin n → Cell n) : Parent K n :=
  fun a g => if g = f a then 1 else 0

def parents (K : Type u) [Field K] (r : Pick n) (q : Jobs n) := cells K (edges r q)

def word (K : Type u) [Field K] (q : Jobs n) : Poly K n :=
  (subprod (cells K (atRow q.1)) (univ.erase q.2)).val

def directions (K : Type u) [Field K] (r : Pick n) (q : Jobs n) (g : Cell n) : Op K n 1 :=
  if g = mark q then (2 : K)⁻¹ • cellOp K (twice r q) else 0

theorem factor (K : Type u) [Field K] (f : Fin n → Cell n) (a : Fin n) :
    (linear K n (cells K f a)).val = X (f a) := by
  simp [linear_apply,cells,ite_smul]

theorem product (K : Type u) [Field K] (f : Fin n → Cell n) :
    (term (cells K f)).val = ∏ a, X (f a) :=
  by simp only [term_apply, factor]

theorem nonzero (K : Type u) [Field K] (r : Pick n) (q : Jobs n) :
    term (parents K r q) ≠ 0 := by
  apply (nonzeroProduct _).mpr
  intro a h
  have e := congrFun h (edges r q a)
  simp [parents,cells] at e

theorem word_eq (K : Type u) [Field K] (q : Jobs n) :
    word K q = ∏ i ∈ univ.erase q.2, X (i,q.1 i) :=
  by simp only [word, subprod, factor, atRow]

theorem repeat_eq (K : Type u) [Field K] (r : Pick n) (q : Jobs n) :
    (term (parents K r q)).val = X (twice r q) * word K q := by
  rw [parents, product, word_eq, ← mul_prod_erase _ _ (mem_univ q.2)]
  simp only [edges,ite_true]
  congr 1
  exact prod_congr rfl fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]; rfl

theorem in_word (K : Type u) [Field K] (r : Pick n) (q : Jobs n) :
    X (twice r q) * pderiv (twice r q) (word K q) = word K q := by
  have h : (r q).val ∈ univ.erase q.2 := mem_erase.mpr ⟨(r q).property,mem_univ _⟩
  rw [word, subprod_derivative, sum_eq_single_of_mem _ h]
  · rw [show cells K (atRow q.1) (r q).val (twice r q) = 1 from ite_eq_left rfl,
      one_smul, twice, ← factor K (atRow q.1) (r q).val]
    exact mul_prod_erase _ (fun i => (linear K n (cells K (atRow q.1) i)).val) h
  · intro i _ ne
    simp [cells, twice, atRow, Ne.symm ne]

theorem factor_two (K : Type u) [Field K] (r : Pick n) (q : Jobs n) :
    pderiv (twice r q) (term (parents K r q)).val = (2 : K) • word K q := by
  rw [repeat_eq, pderiv_mul, in_word, pderiv_X_self, one_mul]
  exact (two_smul K _).symm

theorem mark_action (K : Type u) [Field K] [CharZero K] (r : Pick n) (q : Jobs n)
    (g : Cell n) :
    act (directions K r q g).val (term (parents K r q)).val =
      if g = mark q then word K q else 0 := by
  unfold directions
  split
  · change act ((2 : K)⁻¹ • X (twice r q)) _ = _
    rw [map_smul, LinearMap.smul_apply, act_X, factor_two, inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)]
  · change act (0 : Poly K n) _ = _
    rw [map_zero, LinearMap.zero_apply]

theorem grid_eq (K : Type u) [Field K] [CharZero K] (r : Pick n) (g : Cell n) :
    pderiv g (target K n).val =
      ∑ q, act (directions K r q g).val (term (parents K r q)).val := by
  rw [target_apply, map_sum, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro σ _
  change pderiv g (∏ a, (X (atRow σ a) : Poly K n)) = _
  rw [← product K (atRow σ)]
  change pderiv g (subprod (cells K (atRow σ)) univ).val = _
  rw [subprod_derivative]
  apply sum_congr rfl
  intro a _
  rw [mark_action]
  simp only [cells, ite_smul, one_smul, zero_smul, mark, word]
  rfl

def grid (K : Type u) [Field K] [CharZero K] (r : Pick n) : GridLift (parents K r) :=
  ⟨directions K r, grid_eq K r⟩

theorem cover_of_grid (L : ι → Parent K n) (h : 1 ≤ n) (G : GridLift L) : T0 L h := by
  unfold T0
  rintro _ ⟨f,rfl⟩
  obtain ⟨a,rfl⟩ := firstSymbol_surj f
  rw [← cellOp_sum, map_sum]
  apply Submodule.sum_mem
  intro g _
  rw [map_smul]
  apply Submodule.smul_mem
  have e : ((diff h).flip (target K n)) (cellOp K g) =
      ∑ i, (diff h).flip (term (L i)) (G.d i g) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change act (X g) (target K n).val = _
    rw [act_X]
    exact G.eq g
  rw [e]
  apply Submodule.sum_mem
  intro i _
  exact (Finset.single_le_sum (f := fun i => LinearMap.range ((diff h).flip (term (L i))))
    (fun _ _ => bot_le) (mem_univ i)) (show ((diff h).flip (term (L i))) (G.d i g) ∈
      LinearMap.range ((diff h).flip (term (L i))) from ⟨_,rfl⟩)

theorem cover (K : Type u) [Field K] [CharZero K] (h : 1 ≤ n) (r : Pick n) :
    T0 (parents K r) h := cover_of_grid _ _ (grid K r)

/-- Extend a zero-sum marked prefix with the repeated-cell construction.
The original directions on the entire left summand are preserved. -/
def extend [CharZero K] (hn : 2 ≤ n) (L : ι → Parent K n) (d : ι → Cell n → Op K n 1)
    (zero : ∀ g, ∑ i, act (d i g).val (term (L i)).val = 0) :
    GridLift (Sum.elim L (parents K (pick hn))) where
  d := Sum.elim d (directions K (pick hn))
  eq g := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero, zero_add, grid_eq K (pick hn)]

theorem extended_cover [CharZero K] (hn : 2 ≤ n) (L : ι → Parent K n)
    (d : ι → Cell n → Op K n 1) (zero : ∀ g, ∑ i, act (d i g).val (term (L i)).val = 0) :
    T0 (Sum.elim L (parents K (pick hn))) (by omega) :=
  cover_of_grid _ _ (extend hn L d zero)

end Paper1.Repeated
