module

public import PermExit1.F3Matching

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n : ℕ} (L : Parent K n)

theorem enoughPivots (hn : 1 ≤ n) : width L hn ≤ (leaders (factorSpace L)).card := by
  let M : Matrix (Fin n) (Cell n) K := Matrix.of L
  have er : (leaders (factorSpace L)).card = M.rank := by
    rw [leadCard,← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
    rfl
  let q : Layer K (Fin n) 1 →ₗ[K] (Fin n → K) := Bridge.select K singleton
  have inj : Function.Injective q := by
    intro x y eq
    funext t
    obtain ⟨R,hr⟩ := t
    obtain ⟨i,rfl⟩ := card_eq_one.mp hr
    exact congrFun eq i
  have h : (Phi L 1 hn).map q ≤ Submodule.span K (Set.range M.col) := by
    rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
    obtain ⟨c,rfl⟩ := firstSymbol_surj v
    rw [← cellOp_sum,map_sum,map_sum]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul,map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,(funext (slotMap_X L a)).symm⟩)
  rw [er,Matrix.rank_eq_finrank_span_cols]
  exact ((Phi L 1 hn).equivMapOfInjective q inj).finrank_eq.le.trans (Submodule.finrank_mono h)

theorem pivotDim (W : Ambient K n) (S : Finset (Cell n))
    (hs : S ⊆ leaders (factorSpace L)) (hw : ∀ a ∈ S, slotMap L (X a) ∈ W) :
    S.card ≤ finrank K W := by
  have ex (i : S) : ∃ v ∈ factorSpace L, precedes v i.val :=
    (lead_mem _ _).mp (hs i.property)
  choose f hf lead using ex
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hf i)
  let test (i : S) : Dual K W := ∑ j, c i j • (LinearMap.proj ({j} : Sites n)).domRestrict W
  let x (i : S) : W := ⟨_,hw i i.property⟩
  have e (i j : S) : test i (x j) = f i j.val := by
    rw [← hc i]
    simp [test,x,LinearMap.sum_apply,slotMap_X]
  have b := triangular x (LinearMap.id : W →ₗ[K] W) test (fun i ↦ cellWeight i.val)
    (by intro t ht i;rw [show t = 0 from ht,map_zero])
    (by intro i;rw [e];exact (lead i).1)
    (by
      intro i j ne
      rw [e] at ne
      rcases lt_or_eq_of_le ((lead i).2 _ ne) with h|h
      · exact Or.inr h
      · exact Or.inl (Subtype.ext (cellWeight_inj h.symm)))
  simpa only [Fintype.card_coe] using b.trans (finrank_range_le _)

theorem axisDim (o : Bool) (i : Fin n) :
    (axisSet (leaders (factorSpace L)) o i).card ≤ finrank K (range (rowCombo L o i)) := by
  apply pivotDim L _ _ (filter_subset ..)
  rintro ⟨u,v⟩ h
  have e := (mem_filter.mp h).2
  cases o
  · change u = i at e
    subst u
    exact ⟨_,rowBasis L false i v⟩
  · change v = i at e
    subst v
    exact ⟨_,rowBasis L true i u⟩

variable [CharZero K]

theorem crossDim (n2 : 2 ≤ n) (o : Bool) (i j : Fin n) :
    (axisSet (leaders (factorSpace L)) o i ∪ axisSet (leaders (factorSpace L)) (!o) j).card ≤
    finrank K ↥(range (rowCombo L o i) ⊔ colSide L o i n2 j) := by
  apply pivotDim L _ _ (union_subset (filter_subset ..) (filter_subset ..))
  rintro ⟨u,v⟩ h
  rcases mem_union.mp h with h|h
  · have e := (mem_filter.mp h).2
    apply Submodule.mem_sup_left
    cases o
    · change u = i at e
      subst u
      exact ⟨_,rowBasis L false i v⟩
    · change v = i at e
      subst v
      exact ⟨_,rowBasis L true i u⟩
  · have e := (mem_filter.mp h).2
    apply Submodule.mem_sup_right
    cases o
    · change v = j at e
      subst v
      exact colMember L false i u n2 j
    · change u = j at e
      subst u
      exact colMember L true i v n2 j

theorem wideCross (n2 : 2 ≤ n) (hn : 1 ≤ n) (large : 64000*16 ≤ n)
    (wide : n ≤ 16*width L hn) (i j : Fin n)
    (high : 7*(leaders (factorSpace L)).card ≤ 8*(crossSet (leaders (factorSpace L)) i j).card) :
    etaZ * (n:ℚ)^5 ≤ finrank K (absorbers L n2 5) := by
  have h := enoughPivots L hn
  unfold crossSet at high
  have b := card_union_le (axisSet (leaders (factorSpace L)) false i)
    (axisSet (leaders (factorSpace L)) true j)
  have a₁ := axisDim L false i
  have a₂ := axisDim L true j
  have c₁ := crossDim L n2 false i j
  have c₂ := crossDim L n2 true j i
  simp only [Bool.not_true,Bool.not_false] at c₁ c₂
  rw [union_comm] at c₂
  by_cases big : (axisSet (leaders (factorSpace L)) true j).card ≤
      (axisSet (leaders (factorSpace L)) false i).card
  · exact concentrated (L := L) (hn := hn) n2 false i j large (by omega)
  · exact concentrated (L := L) (hn := hn) n2 true j i large (by omega)

end PermExit1.F3
