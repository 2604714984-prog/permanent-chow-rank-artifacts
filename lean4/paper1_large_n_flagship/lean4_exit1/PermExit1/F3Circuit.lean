module

public import PermExit1.F3Fifth
public import PermExit1.F3Leading

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] {n p : ℕ} {L : Parent K n}

theorem independentFull (h : LinearIndependent K L) (hn : 1 ≤ n) : width L hn = n := by
  let M : Matrix (Fin n) (Cell n) K := Matrix.of L
  have e : M.rank = n := by
    rw [← Matrix.rank_transpose,Matrix.rank_eq_finrank_span_cols]
    change finrank K (Submodule.span K (Set.range L)) = _
    rw [finrank_span_eq_card h,Fintype.card_fin]
  let q : Layer K (Fin n) 1 →ₗ[K] (Fin n → K) := Bridge.select K singleton
  have le : Submodule.span K (Set.range M.col) ≤ (Phi L 1 hn).map q := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,rfl⟩
    exact ⟨_,⟨cellOp K a,rfl⟩,funext (slotMap_X L a)⟩
  rw [Matrix.rank_eq_finrank_span_cols] at e
  exact le_antisymm (by simpa [Layer,Sub,width] using Submodule.finrank_le (Phi L 1 hn))
    (e.ge.trans ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le q (Phi L 1 hn))))

def hasRel (L : Parent K n) (A : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → K, (∃ i ∈ A, c i ≠ 0) ∧ ∀ a, ∑ i ∈ A, c i * L i a = 0

theorem shortestRel (dep : ¬LinearIndependent K L) :
    ∃ A, MinimalDependent L A ∧ 0 < A.card := by
  classical
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,zero,i,hi⟩ := dep
  have rel : hasRel L univ := ⟨c,⟨i,mem_univ _,hi⟩,fun a ↦ by
    simpa using congrFun zero a⟩
  obtain ⟨A,hA,minA⟩ := exists_min_image (univ.filter (hasRel L)) card
    ⟨_,mem_filter.mpr ⟨mem_univ _,rel⟩⟩
  obtain ⟨d,⟨j,hj,dj⟩,hd⟩ := (mem_filter.mp hA).2
  have indep (B : Finset (Fin n)) (sub : B ⊂ A) (v : Fin n → K)
      (hv : ∀ a, ∑ i ∈ B, v i * L i a = 0) (t) (ht : t ∈ B) : v t = 0 := by
    by_contra ne
    exact not_le.mpr (card_lt_card sub) (minA B (mem_filter.mpr ⟨mem_univ _,v,⟨t,ht,ne⟩,hv⟩))
  refine ⟨A,⟨⟨d,?_,hd⟩,indep⟩,card_pos.mpr ⟨_,hj⟩⟩
  intro t ht dt
  have ne : j ≠ t := by rintro rfl;exact dj dt
  exact dj (indep _ (erase_ssubset ht) d (fun a ↦ by
    simpa [dt,hd] using sum_erase_add A (fun i ↦ d i * L i a) ht) j (mem_erase.mpr ⟨ne,hj⟩))

abbrev outsideWords (A : Finset (Fin n)) (d : ℕ) := ↥(powersetCard d Aᶜ)

theorem outsideDisjoint {A : Finset (Fin n)} {d : ℕ} (S : outsideWords A d) :
    Disjoint A S.val := by
  have h := (mem_powersetCard.mp S.property).1
  exact disjoint_left.mpr fun _ ht hs ↦ mem_compl.mp (h hs) ht

variable {A : Finset (Fin n)}

def relTest (A : Finset (Fin n)) (c : Fin n → K) (S : outsideWords A (p-1)) :
    Dual K (Layer K (Fin n) p) :=
  ∑ i ∈ A, c i • ((LinearMap.proj (insert i S.val)).comp embedLayer)

theorem relTest_apply (c : Fin n → K) (S : outsideWords A (p-1)) (x : Layer K (Fin n) p) :
    relTest A c S x = ∑ i ∈ A, c i * embedLayer x (insert i S.val) := by
  simp [relTest,LinearMap.sum_apply]

theorem relTest_zero {c : Fin n → K} (h : ∀ a, ∑ i ∈ A, c i * L i a = 0)
    (S : outsideWords A (p-1)) (hp : p ≤ n) (v : Op K n p) :
    relTest A c S (phi L p hp v) = 0 := by
  have E : ∑ i ∈ A, c i • L i = 0 := by funext a;simpa using h a
  have D : ∑ i ∈ A, c i • (linear K n (L i)).val = 0 := by
    simpa only [map_sum,map_smul,map_zero,Submodule.coe_sum,Submodule.coe_smul_of_tower,
      Submodule.coe_zero] using congrArg (fun w ↦ (linear K n w).val) E
  have hh : ∑ i ∈ A, c i • (subprod L (insert i S.val)).val = 0 := by
    calc
      _ = (∑ i ∈ A, c i • (linear K n (L i)).val) * (subprod L S.val).val := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        simp only [subprod,prod_insert (disjoint_left.mp (outsideDisjoint S) hi),smul_mul_assoc]
      _ = 0 := by rw [D,zero_mul]
  rw [relTest_apply,embed_phi]
  simpa only [map_sum,map_smul,constantCoeff_smul,smul_eq_mul,map_zero,slotMap_apply] using
    congrArg (fun w ↦ constantCoeff (act v.val w)) hh

theorem shortLoss (hp : p ≤ n) (pos : 0 < p) (rel : hasRel L A) :
    (n-A.card).choose (p-1) + finrank K (Phi L p hp) ≤ n.choose p := by
  obtain ⟨c,⟨i,hi,hc⟩,h⟩ := rel
  let I := outsideWords A (p-1)
  let col (S : I) : Sub (Fin n) p := ⟨insert i S.val,by
    rw [card_insert_of_notMem (disjoint_left.mp (outsideDisjoint S) hi),
      (mem_powersetCard.mp S.property).2];omega⟩
  let u (S : I) := (Pi.single (col S) (1 : K) : Layer K (Fin n) p)
  have diag (S T : I) : relTest A c S (u T) = if S = T then c i else 0 := by
    rw [relTest_apply,show u T = _ from rfl,singleWord,sum_eq_single_of_mem i hi]
    · have e : insert i S.val = insert i T.val ↔ S = T := by
        constructor
        · intro w
          have v := congrArg (fun R : Finset (Fin n) ↦ R.erase i) w
          apply Subtype.ext
          simpa only [erase_insert (disjoint_left.mp (outsideDisjoint S) hi),
            erase_insert (disjoint_left.mp (outsideDisjoint T) hi)] using v
        · rintro rfl; rfl
      simp [col,unit,e]
    · intro j hj ne
      have nt := disjoint_left.mp (outsideDisjoint T) hj
      have neq : insert j S.val ≠ (col T).val := fun eq ↦ by
        have ht : j ∈ (col T).val := eq ▸ mem_insert_self j S.val
        exact nt ((mem_insert.mp ht).resolve_left ne)
      simp [unit,neq]
  let V := Phi L p hp
  have b := triangular u V.mkQ (relTest A c (p := p)) (fun _ ↦ 0)
    (by
      intro x hx S
      obtain ⟨v,rfl⟩ := (Submodule.Quotient.mk_eq_zero V).mp hx
      exact relTest_zero h S hp v)
    (by intro S;simpa [diag] using hc) (by
      intro S T hz
      by_cases e : S = T
      · exact Or.inl e
      · simp [diag,e] at hz)
  have hq := V.finrank_quotient_add_finrank
  rw [layer_finrank] at hq
  have m := b.trans (Submodule.finrank_le _)
  simp only [I,outsideWords,Fintype.card_coe,card_powersetCard,card_compl,Fintype.card_fin] at m
  exact (Nat.add_le_add_right m _).trans hq.le

end PermExit1.F3
