module

public import PermExit1.F3Pieces

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

variable {H F R : Sites n} {x w : Sq K (Fin n)}

/-- Terms meeting the read set vanish either by purity or by triangularity. -/
theorem peelMul (hf : F ⊆ H)
    (hz : (∀ T, ¬ Disjoint T H → w T = 0) ∨ (∀ T, T ∩ H ⊂ F → x T = 0)) :
    peel K H F (sqMul w x) = sqMul (peel K H ∅ w) (peel K H F x) := by
  funext S
  rw [peel_apply,sqMul_apply,sqMul_apply]
  by_cases hd : Disjoint S H
  · rw [ite_eq_left hd]
    have he : ∑ T ∈ (S ∪ F).powerset, w T * x ((S ∪ F) \ T) =
        ∑ T ∈ S.powerset, w T * x ((S ∪ F) \ T) := by
      symm
      apply sum_subset (powerset_mono.mpr subset_union_left)
      intro T ht ht'
      rw [mem_powerset] at ht ht'
      rw [disjoint_left] at hd
      rcases hz with h | h
      · rw [h T (by rw [disjoint_left]; grind), zero_mul]
      · rw [h _ (by constructor <;> grind),mul_zero]
    rw [he]
    apply sum_congr rfl
    intro T ht
    rw [mem_powerset] at ht
    have eq : (S ∪ F) \ T = S \ T ∪ F := by
      rw [disjoint_left] at hd
      ext
      grind
    rw [peel_apply, peel_apply, ite_eq_left (disjoint_of_subset_left ht hd),
      ite_eq_left (disjoint_of_subset_left sdiff_subset hd),union_empty,eq]
  · rw [ite_eq_right hd]
    symm
    apply sum_eq_zero
    intro T _
    rw [peel_apply,peel_apply]
    by_cases h : Disjoint T H
    · have hn : ¬ Disjoint (S \ T) H := by
        rw [disjoint_left] at hd h ⊢
        grind
      rw [ite_eq_right hn, mul_zero]
    · rw [ite_eq_right h,zero_mul]

theorem queryMul {i : Fin n} (hi : i ∈ R) {W Y Z : Ambient K n} (hw : w ∈ pure R W)
    (hm : ∀ y ∈ Y, sqMul w y ∈ Z) :
    (∀ y ∈ (query i Y).1, sqMul w y ∈ (query i Z).1) ∧
    (∀ y ∈ (query i Y).2, sqMul w y ∈ (query i Z).2) := by
  have hz (T : Sites n) (h : ¬ Disjoint T {i}) : w T = 0 :=
    pure_zero hw T fun e ↦ h (disjoint_of_subset_right (singleton_subset_iff.mpr hi) e)
  have he : peel K {i} ∅ w = w := by
    ext S
    rw [peel_apply,union_empty]
    split
    next => rfl
    next h => exact (hz _ h).symm
  have hp (A : Sites n) (ha : A ⊆ {i}) (y : Sq K (Fin n)) :
      peel K {i} A (sqMul w y) = sqMul w (peel K {i} A y) := by
    rw [peelMul ha (.inl hz),he]
  constructor
  · rintro _ ⟨y,hy,rfl⟩
    exact ⟨_,hm _ hy,hp _ Subset.rfl _⟩
  · rintro _ ⟨y,hy,rfl⟩
    refine ⟨_,⟨hm _ hy.1,?_⟩,hp _ (empty_subset _) _⟩
    apply mem_ker.mpr
    rw [hp _ Subset.rfl,mem_ker.mp hy.2,map_zero]

def pathSlice (Y : Ambient K n) : List (Fin n × Bool) → Ambient K n
  | [] => Y
  | (i,b) :: p => pathSlice (if b then (query i Y).1 else (query i Y).2) p

theorem pathMul {W : Ambient K n} (hw : w ∈ pure R W) (p : List (Fin n × Bool))
    (hp : ∀ t ∈ p, t.1 ∈ R) (Y Z : Ambient K n) (hm : ∀ y ∈ Y, sqMul w y ∈ Z) :
    ∀ y ∈ pathSlice Y p, sqMul w y ∈ pathSlice Z p := by
  induction p generalizing Y Z with
  | nil => exact hm
  | cons t p ih =>
    obtain ⟨i,b⟩ := t
    have he := queryMul (i := i) (hp _ (List.mem_cons_self ..)) hw hm
    simp only [pathSlice]
    apply ih (fun t ht ↦ hp t (List.mem_cons_of_mem _ ht))
    cases b
    · exact he.2
    · exact he.1

theorem triangle (o : FewFirst H) (Y : Ambient K n) (a b : Fin o.d) (h : b ≤ a)
    (hx : x ∈ priorSpace o Y a) (w : Sq K (Fin n)) :
    pieces K o b (sqMul w x) = sqMul (peel K H ∅ w) (pieces K o b x) := by
  apply peelMul (o.enum b).property
  right
  intro T ht
  apply prior_zero o Y a hx
  apply lt_of_lt_of_le _ h
  apply o.prior
  rw [Equiv.apply_symm_apply]
  exact card_lt_card ht

theorem liftPiece (W W₀ Y Z : Ambient K n) (hp : W₀ ≤ pure R W)
    (hv : Submodule.map₂ sqMul W Y ≤ Z) (p : List (Fin n × Bool))
    (hr : ∀ t ∈ p, t.1 ∈ R) (o : FewFirst H) (a : Fin o.d) :
    Submodule.map₂ sqMul (W₀.map (peel K H ∅)) (piece o (pathSlice Y p) a) ≤
      piece o (pathSlice Z p) a := by
  apply Submodule.map₂_le.mpr
  rintro _ ⟨w,hw,rfl⟩ _ ⟨x,hx,rfl⟩
  have he := (mem_prefix _ _ _ _).mp hx
  refine ⟨sqMul w x, ?_, triangle o _ a a le_rfl hx w⟩
  apply (mem_prefix _ _ _ _).mpr
  refine ⟨pathMul (hp hw) p hr Y Z (Submodule.map₂_le.mp hv w (hp hw).1) x he.1,?_⟩
  intro b hb
  rw [mem_ker, triangle o _ a b (le_of_lt (show b < a from hb)) hx,
    mem_ker.mp (he.2 b hb), map_zero]

end PermExit1.F3
