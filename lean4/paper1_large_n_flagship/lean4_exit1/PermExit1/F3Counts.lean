module

public import PermExit1.F3CubicLead
public import PermExit1.F3QuinticLead
public import PermExit1.F3PowerDim

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset Module LinearMap

variable {K : Type*} [Field K] {n d : ℕ} {L : Parent K n}

theorem footprintCost (S : Finset (Fin d → Cell n)) :
    S.card ≤ (S.image footprint).card * (d*d)^d := by
  let box (p : Sites n × Sites n) :=
    Fintype.piFinset (fun _ : Fin d ↦ p.1 ×ˢ p.2)
  have h : S ⊆ (S.image footprint).biUnion box := by
    intro a ha
    refine mem_biUnion.mpr ⟨_,mem_image_of_mem footprint ha,Fintype.mem_piFinset.mpr ?_⟩
    intro i
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_image_of_mem _ (mem_univ i)⟩
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  rw [← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro p hp
  obtain ⟨a,_,rfl⟩ := mem_image.mp hp
  simp only [box,Fintype.card_piFinset,prod_const,card_product,card_univ,Fintype.card_fin]
  have b (f : Fin d → Fin n) : (univ.image f).card ≤ d := by
    simpa using (card_image_le (s := univ) (f := f))
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (b _) (b _)) _

theorem manyWords {I : Type*} [Fintype I] {n2 : 2 ≤ n} {hd : d ≤ n}
    (a : I → Fin d → Cell n) (ha : Function.Injective a)
    (valid : ∀ i, represented L n2 hd (a i)) :
    Fintype.card I ≤ finrank K (range (sourceRead L n2 d hd)) * (d*d)^d := by
  have e := footprintCost (univ.image a)
  rw [card_image_of_injective _ ha,card_univ] at e
  refine e.trans (Nat.mul_le_mul_right _ (countFootprints _ ?_))
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact valid i

theorem smallSample {I : Type*} (S : Finset I) (r : ℕ) (h : r ≤ S.card) :
    ∃ f : Fin r → I, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin r) ≤ Fintype.card ↥S by simpa)
  exact ⟨fun x ↦ (f x).val,Subtype.val_injective.comp f.injective,fun x ↦ (f x).property⟩

def axisSet (S : Finset (Cell n)) (o : Bool) (i : Fin n) :=
  S.filter fun a ↦ (if o then a.2 else a.1) = i

def axisLabels (S : Finset (Cell n)) (o : Bool) (i : Fin n) :=
  univ.filter fun b ↦ orient o i b ∈ S

theorem axisSize (S : Finset (Cell n)) (o : Bool) (i : Fin n) :
    (axisSet S o i).card = (axisLabels S o i).card := by
  symm
  apply card_bij (fun b _ ↦ orient o i b)
  · intro b h
    exact mem_filter.mpr ⟨(mem_filter.mp h).2,by cases o <;> rfl⟩
  · intro b _ c _ h
    cases o <;> simpa [orient] using h
  · rintro ⟨x,y⟩ h
    obtain ⟨h₁,e⟩ := mem_filter.mp h
    cases o
    · change x = i at e
      subst x
      exact ⟨y,mem_filter.mpr ⟨mem_univ _,h₁⟩,rfl⟩
    · change y = i at e
      subst y
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,h₁⟩,rfl⟩

abbrev Picks (n r : ℕ) := Fin n → Fin r

/-- Pick distinct columns with the required row at each of the five positions. -/
theorem fiveColumns (A B : Sites n) (r : ℕ) (a : 5*r ≤ A.card) (b : 5*r ≤ B.card) :
    ∃ s : Picks 5 r → Fin 5 → Fin n, Function.Injective s ∧
      ∀ x, Function.Injective (s x) ∧ s x 0 ∈ A ∧ s x 1 ∈ A ∧ s x 2 ∈ B ∧
        s x 3 ∈ A ∧ s x 4 ∈ B := by
  let pool (i : Fin 5) := if i = 2 ∨ i = 4 then B else A
  have sz (i : Fin 5) : 5*r ≤ (pool i).card := by unfold pool;split <;> assumption
  have pick (S : Sites n) (i : Fin 5) (hs : S.card ≤ i.val*r) :
      ∃ T ⊆ pool i, T.card = r ∧ Disjoint T S := by
    have h := card_le_card_sdiff_add_card (s := pool i) (t := S)
    have u : i.val*r ≤ 4*r := Nat.mul_le_mul_right r (by omega)
    obtain ⟨T,t,w⟩ := exists_subset_card_eq (s := pool i \ S) (n := r)
      (by have := sz i;omega)
    exact ⟨T,t.trans sdiff_subset,w,disjoint_left.mpr fun x hx ↦ (mem_sdiff.mp (t hx)).2⟩
  have exist (k : ℕ) (hk : k ≤ 5) :
      ∃ t : Fin 5 → Sites n, (∀ i, i.val < k → t i ⊆ pool i ∧ (t i).card = r) ∧
        ∀ i j, i.val < k → j.val < k → i ≠ j → Disjoint (t i) (t j) := by
    induction k with
    | zero => exact ⟨fun _ ↦ ∅,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨t,ht,hp⟩ := ih (by omega)
      let z : Fin 5 := ⟨k,hk⟩
      let R := (univ : Finset (Fin 5)).filter fun i ↦ i < z
      have cr : R.card ≤ k := by
        have e : R = Finset.Iio z := by ext;simp [R]
        rw [e,Fin.card_Iio]
      have ub : (R.biUnion t).card ≤ z.val*r := by
        refine card_biUnion_le.trans ?_
        rw [show ∑ i ∈ R, (t i).card = ∑ _ ∈ R, r from sum_congr rfl (fun i hi ↦ (ht i (mem_filter.mp hi).2).2),
          sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right r cr
      obtain ⟨T,sub,cardT,ds⟩ := pick _ z ub
      have di (i : Fin 5) (hi : i.val < k) : Disjoint T (t i) :=
        ds.mono_right (subset_biUnion_of_mem t (mem_filter.mpr ⟨mem_univ _,hi⟩))
      refine ⟨fun i ↦ if i = z then T else t i,?_,?_⟩
      · intro i hi
        dsimp only
        split
        · subst i;exact ⟨sub,cardT⟩
        next ne => exact ht i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) (fun e ↦ ne (Fin.ext e)))
      · intro i j hi hj ne
        have ez : z.val = k := rfl
        dsimp only
        split <;> split
        · grind
        · exact di j (by omega)
        · exact (di i (by omega)).symm
        · exact hp i j (by omega) (by omega) ne
  obtain ⟨t,ht,hd⟩ := exist 5 le_rfl
  choose f inj mem using fun i ↦ smallSample (t i) r (ht i i.isLt).2.ge
  refine ⟨fun x i ↦ f i (x i),fun x y h ↦ funext fun i ↦ inj i (congrFun h i),?_⟩
  intro x
  have m (i) := (ht i i.isLt).1 (mem i (x i))
  refine ⟨?_,m 0,m 1,m 2,m 3,m 4⟩
  intro i j h
  by_contra ne
  change f i (x i) = f j (x j) at h
  exact disjoint_left.mp (hd i j i.isLt j.isLt ne) (mem i (x i)) (h.symm ▸ mem j (x j))

theorem quintInject (o : Bool) (i j : Fin n) :
    Function.Injective (quint o i j) := by
  intro s t h
  funext x
  have e := congrFun h x
  cases o <;> fin_cases x <;> simpa [quint,orient] using e

theorem heavyBound [CharZero K] (n2 : 2 ≤ n) (hd : 5 ≤ n) (o : Bool)
    (i j : Fin n) (ij : i ≠ j) (r : ℕ)
    (hi : 5*r ≤ (axisSet (leaders (factorSpace L)) o i).card)
    (hj : 5*r ≤ (axisSet (leaders (factorSpace L)) o j).card) :
    r^5 ≤ finrank K (range (sourceRead L n2 5 hd)) * (5*5)^5 := by
  rw [axisSize] at hi hj
  obtain ⟨s,hs,h⟩ := fiveColumns _ _ r hi hj
  have f (x : Picks 5 r) : represented L n2 hd (quint o i j (s x)) := by
    obtain ⟨hinj,h₀,h₁,h₂,h₃,h₄⟩ := h x
    refine quinticRep n2 hd o i j (s x) ij hinj ?_
    intro t
    fin_cases t
    · exact (mem_filter.mp h₀).2
    · exact (mem_filter.mp h₁).2
    · exact (mem_filter.mp h₂).2
    · exact (mem_filter.mp h₃).2
    · exact (mem_filter.mp h₄).2
  simpa [Picks] using manyWords _ ((quintInject o i j).comp hs) f

end PermExit1.F3
