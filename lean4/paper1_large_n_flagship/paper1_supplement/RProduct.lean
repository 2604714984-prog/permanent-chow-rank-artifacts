import PAligned

/-! Product identities in Theorem 2, and the actual relation spaces in Theorem 3.
No condition is imposed on the parents outside the selected family. -/
noncomputable section
namespace Paper1.Paper
open PermExit1 PermExit1.F4_0 PermExit1.F4_Chi.Kernel
open Paper1Check Finset MvPolynomial Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800

def products (L : ι → Parent K n) (E : Finset ι) (o : Bool) (d : Fin n → Kˣ)
    (s : E → SigmaN n) (r : E → Kˣ) : Prop :=
  ∀ i : E, prodForm (L i) = (r i : K) •
    ∏ j, ∑ a, ((d a : K) * rowSign K (s i) a) •
      (X (if o then (j,a) else (a,j)) : Poly K n)

theorem products_iff (L : ι → Parent K n) (E : Finset ι) (o : Bool)
    (d : Fin n → Kˣ) (s : E → SigmaN n) (r : E → Kˣ) :
    products L E o d s r ↔ ∀ i : E, term (L i) = (r i : K) • signTerm (s i) d o := by
  unfold products
  apply forall_congr'
  intro i
  rw [← signTerm_apply, ← Subtype.coe_inj, Submodule.coe_smul_of_tower]
  rfl

theorem recover_slots (hn : 0 < n) (L : ι → Parent K n) (E : Finset ι)
    (o : Bool) (d : Fin n → Kˣ) (s : E → SigmaN n) (r : E → Kˣ)
    (h : products L E o d s r) :
    ∃ π : E → Equiv.Perm (Fin n), ∃ a : E → Fin n → Kˣ,
      (∀ (i : E) j, linear K n (L i (π i j)) =
        (a i j : K) • linear K n (signParent (s i) d o j)) ∧
      ∀ i, ∏ j, a i j = r i := by
  have eq := (products_iff L E o d s r).mp h
  have nz (i : E) : ∀ j, L i j ≠ 0 := by
    apply (nonzeroProduct _).mp
    rw [eq i]
    apply smul_ne_zero (r i).ne_zero
    apply (nonzeroProduct _).mpr
    intro j hj
    let z : Fin n := ⟨0, hn⟩
    have p : signParent (s i) d o j (pos o z j) ≠ 0 := by simp [sign_ne]
    exact p (by rw [hj]; rfl)
  choose π a hs using fun i : E => slot_match (L i) hn (nz i) (s i) d o (r i) (eq i)
  exact ⟨π, a, fun i => (hs i).1, fun i => (hs i).2⟩

def completeProducts (L : ι → Parent K n) (E : Finset ι) : Prop :=
  ∃ o d s r, products L E o d s r ∧ Function.Bijective s

theorem complete_iff (hn : 0 < n) (L : ι → Parent K n) (E : Finset ι) :
    Complete L E ↔ completeProducts L E := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c.o,c.d,c.s,c.ρ,(products_iff ..).mpr c.eq,h⟩
  · rintro ⟨o,d,s,r,eq,h⟩
    obtain ⟨π,a,ha,hr⟩ := recover_slots hn L E o d s r eq
    exact ⟨⟨o,d,s,r,π,a,(products_iff ..).mp eq,ha,hr⟩,h⟩

theorem line_iff (hn : 0 < n) (L : ι → Parent K n) (E : Finset ι) :
    Line L E ↔ ∃ o d s r, products L E o d s r := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.o,c.d,c.s,c.ρ,(products_iff ..).mpr c.eq⟩
  · rintro ⟨o,d,s,r,eq⟩
    obtain ⟨π,a,ha,hr⟩ := recover_slots hn L E o d s r eq
    exact ⟨⟨o,d,s,r,π,a,(products_iff ..).mp eq,ha,hr⟩⟩

variable [Fintype ι]

def weightedProducts (w : ι → K) (L : ι → Parent K n) : Prop :=
  completeProducts L univ ∧
  (∀ o d s r, products L univ o d s r → Function.Bijective s →
    ∀ i : (univ : Finset ι),
      ((2^(n-1) : ℕ) : K) * (∏ a, (d a : K)) * w i * (r i : K) =
        ∏ a, rowSign K (s i) a) ∧
  ∀ v : ι → K, (∑ i, v i • prodForm (L i)) = perm K n → v = w

theorem weighted_iff (hn : 0 < n) (w : ι → K) (L : ι → Parent K n) :
    Weighted w L ↔ weightedProducts w L := by
  constructor
  · rintro ⟨c,f,u⟩
    refine ⟨(complete_iff hn ..).mp c,?_,u⟩
    intro o d s r eq h
    obtain ⟨π,a,ha,hr⟩ := recover_slots hn L univ o d s r eq
    exact f ⟨o,d,s,r,π,a,(products_iff ..).mp eq,ha,hr⟩ h
  · rintro ⟨c,f,u⟩
    exact ⟨(complete_iff hn ..).mpr c,fun e h =>
      f e.o e.d e.s e.ρ ((products_iff ..).mpr e.eq) h,u⟩

def includeRelations (L : ι → Parent K n) :
    Rel (family Y L) →ₗ[K] Rel (family T L) where
  toFun x := ⟨fun i => ⟨(x.val i).val, inclusion _ (x.val i).property⟩, x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem bij_of_dims {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module K U] [Module K W] [Module.Finite K U] [Module.Finite K W]
    (f : U →ₗ[K] W) (eq : finrank K U = finrank K W) (h : Function.Injective f) :
    Function.Bijective f :=
  ⟨h,(injective_iff_surjective_of_finrank_eq_finrank (f:=f) eq).mp h⟩

theorem all_relations (L : ι → Parent K n) (eq : delta L = Delta L) :
    Function.Bijective (includeRelations L) := by
  refine bij_of_dims (K:=K) (U:=Rel (family Y L)) (W:=Rel (family T L))
    (includeRelations L) eq ?_
  intro x y a
  exact Subtype.ext (funext fun i => Subtype.ext
    (congrArg (fun z : Rel (family T L) => (z.val i).val) a))

theorem statement :
    ∃ M W B : ℕ, 3 ≤ B ∧ B ≤ M ∧ W = M ∧
    ∀ (K : Type u) [Field K] [CharZero K] (n : ℕ),
      (2 ≤ n → SumOfProducts K n (2^(n-1))) ∧
      (M ≤ n → IsLeast {m | SumOfProducts K n m} (2^(n-1))) ∧
      ∀ (ι : Type v) [Fintype ι] (L : ι → Fin n → (Fin n × Fin n) → K),
        (W ≤ n → Fintype.card ι = 2^(n-1) → ∀ w : ι → K,
          (∑ i, w i • prodForm (L i)) = perm K n → weightedProducts w L) ∧
        (B ≤ n → firsts (perm K n) ≤ ⨆ i, firsts (prodForm (L i)) →
          2^(n-1) ≤ Fintype.card ι ∧ (Fintype.card ι = 2^(n-1) →
            (∀ i, prodForm (L i) ≠ 0) ∧ completeProducts L univ ∧
            Delta L = n-1 ∧ delta L = n-1 ∧ Function.Bijective (includeRelations L))) := by
  obtain ⟨M,W,B,b,m,w,h⟩ := aligned.{u,v}
  refine ⟨M,W,B,b,m,w,?_⟩
  intro K _ _ n
  obtain ⟨a,c,d⟩ := h K n
  refine ⟨a,c,?_⟩
  intro ι _ L
  obtain ⟨f,g⟩ := d ι L
  constructor
  · intro hn len v eq
    exact (weighted_iff (by omega) v L).mp (f hn len v eq)
  · intro hn cov
    obtain ⟨ge,sharp⟩ := g hn cov
    refine ⟨ge,?_⟩
    intro len
    obtain ⟨nz,co,t,y⟩ := sharp len
    have ht : Delta L = n-1 := t
    have hy : delta L = n-1 := y
    exact ⟨nz,(complete_iff (by omega) ..).mp co,ht,hy,all_relations L (hy.trans ht.symm)⟩

end Paper1.Paper

/-! The operator product in the numerical calculation in Lemma 21. -/
namespace Paper1.Paper
open Perm86.P1

theorem output_four {c : ℝ} (S : SpectralData 8 2 2 c) :
    layerTrace 4 S.T = 1 ∧ S.zeroLetter ((4:ℂ)/8) / S.plus = 7/6 ∧
    layerTrace 4 S.T - S.zeroLetter ((4:ℂ)/8) / S.plus =
      (28/6) * (-((4:ℂ)/8) * (1-4/8) / (8-1)) ∧
    layerTrace 4 S.T - S.zeroLetter ((4:ℂ)/8) / S.plus = -(1/6) := by
  have ht : (S.total : ℂ) ≠ 0 := by exact_mod_cast S.positiveConstants.1.ne'
  have a : Nat.choose (2+2) 2 = 6 := by decide
  have b : Nat.choose 8 2 = 28 := by decide
  have tr : layerTrace 4 S.T = 1 := by
    rw [S.traceT (by decide), SpectralData.plus, a, b]
    push_cast
    field_simp
  have z : S.zeroLetter ((4:ℂ)/8) / S.plus = 7/6 := by
    rw [S.zeroLetterEval, SpectralData.plus, a, b]
    norm_num
    field_simp
    ring
  rw [tr,z]
  norm_num

end Paper1.Paper
