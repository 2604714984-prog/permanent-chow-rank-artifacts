module

public import PermExit1.BridgeScale
public import PermExit1.F2
public import Mathlib.Data.Sym.Card
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

abbrev Aux (q d : ℕ) := Sym (Fin q) d

def Adj {K : Type*} [CommRing K] {m q : ℕ} (s : ℕ) (l : Matrix (Fin m) (Fin q) K) :
    Matrix (Sub (Fin m) (s+1) × Aux q s) (Sub (Fin m) s × Aux q (s+1)) K :=
  Matrix.of fun T S ↦ ∑ i ∈ S.1.valᶜ, ∑ a : Fin q,
    if T.1.val = insert i S.1.val ∧ S.2.val = a ::ₘ T.2.val then
      (S.2.val.count a : K) * l i a else 0

theorem adjSize (m s q : ℕ) (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q) :
    Fintype.card (Sub (Fin m) (s+1) × Aux q s) =
      Fintype.card (Sub (Fin m) s × Aux q (s+1)) ∧
    Fintype.card (Sub (Fin m) s × Aux q (s+1)) = q * m.choose q * catalan s := by
  simp only [Sub, Aux, Fintype.card_prod, Fintype.card_finset_len, Sym.card_sym_eq_choose,
    Fintype.card_fin]
  rw [show q+s-1 = m-(s+1) by omega, show q+(s+1)-1 = m-s by omega]
  constructor
  · have e := Nat.choose_mul (n := m) (k := s+1+s) (s := s+1) (by omega)
    have f := Nat.choose_mul (n := m) (k := s+1+s) (s := s) (by omega)
    rw [show s+1+s-(s+1) = s by omega, ← Nat.choose_symm (by omega : s+1 ≤ s+1+s),
      show s+1+s-(s+1) = s by omega] at e
    rw [show s+1+s-s = s+1 by omega] at f
    exact e.symm.trans f
  · apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < s+1)
    rw [mul_assoc, Nat.choose_succ_right_eq, show m-s-s = q by omega, ← mul_assoc]
    have e := Nat.choose_mul (n := m) (k := 2*s) (s := s) (by omega)
    rw [show 2*s-s = s by omega, ← Nat.choose_symm (by omega : 2*s ≤ m),
      show m-2*s = q by omega, ← Nat.centralBinom, ← succ_mul_catalan_eq_centralBinom] at e
    rw [← e]
    ring

/-- Canonical complement indexing with Kronecker tests. -/
theorem board_basis_canonical [CharZero K] (hj : j ≤ n) :
    ∃ b : Basis (Board.At n j) K (range (Board.polar K n (n-j))),
      (∀ s, b s = Board.generator K (complement hj s.1, complement hj s.2)) ∧
      ∀ s t, Board.test (Board.opposite (Board.forget t)) (b s).val =
        if t = s then 1 else 0 := by
  classical
  let e := Equiv.prodCongr (complement hj) (complement hj)
  let b := (Basis.ofEquivFun (Board.coords K n (n-j))).reindex e.symm
  have he (s : Board.At n j) : b s = Board.generator K (e s) := by
    rw [show b s = _ from Basis.reindex_apply _ _ _, Basis.coe_ofEquivFun]
    change (∑ t, (Pi.single (e s) 1 : Board.At n (n-j) → K) t • Board.generator K t) = _
    simp [Pi.single_apply]
  refine ⟨b, he, ?_⟩
  intro s t
  rw [he, show Board.opposite (Board.forget t) = Board.forget (e t) from rfl]
  unfold Board.generator
  simp only [Board.test_graph, Board.forget_injective.eq_iff, e.injective.eq_iff]

section Simultaneous

variable {X : Type*} [AddCommGroup X] [Module K X] {ι : Type*}

/-- Avoid finitely many proper subspaces by moving on one affine line. -/
theorem avoidSpaces [Infinite K] (U : ι → Submodule K X) (s : Finset ι) :
    ∃ x : X, ∀ i ∈ s, U i ≠ ⊤ → x ∉ U i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx⟩ := ih
    by_cases hi : U i = ⊤
    · exact ⟨x, by simpa [hi] using hx⟩
    obtain ⟨y,hy⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hi)
    let bad (j : ι) := {t : K | U j ≠ ⊤ ∧ x + t • y ∈ U j}
    have hf : (⋃ j : ↥(insert i s), bad j.val).Finite := by
      apply Set.finite_iUnion
      intro j
      apply Set.Subsingleton.finite
      rintro t ⟨ht,h⟩ u ⟨_,g⟩
      by_contra ne
      have hh := (U j.val).sub_mem h g
      rw [add_sub_add_left_eq_sub, ← sub_smul, Submodule.smul_mem_iff _
        (sub_ne_zero.mpr ne)] at hh
      rcases mem_insert.mp j.property with he | hj
      · exact hy.2 (he ▸ hh)
      · exact hx _ hj ht (by simpa using (U j.val).sub_mem h ((U j.val).smul_mem t hh))
    obtain ⟨t,ht⟩ := hf.exists_notMem
    exact ⟨x+t • y, fun j hj h h' ↦ ht (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h,h'⟩)⟩

theorem sampleRanks [Infinite K] [Fintype ι] {Y : ι → Type*}
    [∀ i, AddCommGroup (Y i)] [∀ i, Module K (Y i)] [∀ i, FiniteDimensional K (Y i)]
    (f : ∀ i, X →ₗ[K] Y i) (r : ℕ) :
    ∃ x : Fin r → X, ∀ i, finrank K (Submodule.span K (Set.range (f i ∘ x))) =
      min r (rk (f i)) := by
  induction r with
  | zero => exact ⟨fun j ↦ Fin.elim0 j, by simp⟩
  | succ r ih =>
    obtain ⟨x,hx⟩ := ih
    let V (i : ι) := Submodule.span K (Set.range (f i ∘ x))
    obtain ⟨y,hy⟩ := avoidSpaces (fun i ↦ (V i).comap (f i)) univ
    refine ⟨Fin.cons y x, fun i ↦ ?_⟩
    rw [Fin.comp_cons, Fin.range_cons, Submodule.span_insert, sup_comm]
    change finrank K ↥(V i ⊔ _) = _
    have he : finrank K (V i) = min r (rk (f i)) := hx i
    have hl : V i ≤ range (f i) :=
      Submodule.span_le.mpr (by rintro _ ⟨a,rfl⟩; exact ⟨x a,rfl⟩)
    by_cases h : f i y ∈ V i
    · have ht : (V i).comap (f i) = ⊤ := by
        by_contra hne
        exact hy i (mem_univ _) hne h
      have hv : range (f i) ≤ V i := by
        rintro _ ⟨z,rfl⟩
        exact show z ∈ (V i).comap (f i) from ht.symm ▸ Submodule.mem_top
      rw [sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h))]
      have : finrank K (V i) = rk (f i) := congrArg (fun S : Submodule K (Y i) ↦ finrank K S)
        (le_antisymm hl hv)
      omega
    · rw [Submodule.finrank_sup_span_singleton h]
      have : finrank K (V i) < rk (f i) := Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne hl (fun eq ↦ h (eq.symm ▸ LinearMap.mem_range_self _ y)))
      omega

end Simultaneous

def singleton (i : Fin n) : Sub (Fin n) 1 := ⟨{i}, by simp⟩

def project (K : Type*) [Field K] (S : Finset (Fin n)) :=
  select K (fun i : S ↦ singleton i.val)

def rows {q : ℕ} (l : Matrix (Fin n) (Fin q) K) (A : Finset (Fin n)) :=
  l.submatrix (Subtype.val : A → Fin n) _root_.id

theorem simultaneous [Infinite K] (q : ℕ) (V : Space K n 1) :
    ∃ l : Matrix (Fin n) (Fin q) K, (∀ a, ∃ v ∈ V, ∀ i, l i a = v (singleton i)) ∧
    ∀ A : Sub (Fin n) q, (rows l A.val).rank = finrank K (V.map (project K A.val)) := by
  let f (A : Sub (Fin n) q) := (project K A.val).domRestrict V
  obtain ⟨x,hx⟩ := sampleRanks f q
  refine ⟨Matrix.of fun i a ↦ (x a).val (singleton i),
    fun a ↦ ⟨_,(x a).property,fun _ ↦ rfl⟩, fun A ↦ ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  change finrank K (Submodule.span K (Set.range (f A ∘ x))) = _
  rw [hx, min_eq_right, rk, range_domRestrict]
  exact (Submodule.finrank_le _).trans (by rw [finrank_pi, Fintype.card_coe, A.property])

end PermExit1.F3
