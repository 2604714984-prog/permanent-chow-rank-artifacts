module

public import PermExit1.F3Lift

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n j : ℕ}

section Projection
variable {M : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  (P Q : M →ₗ[K] M) (Y T U D : Submodule K M)

def absent (P Q : M →ₗ[K] M) (Y : Submodule K M) := (Y ⊓ ker P).map Q

theorem projectionBound (hd : D ≤ absent P Q Y) (hu : D ≤ U)
    (hl : T ≤ (Y ⊓ (U ⊔ absent P Q Y).comap Q).map P) :
    finrank K (Y.map Q) + finrank K D + finrank K T ≤
      finrank K (absent P Q Y) + finrank K U + finrank K (Y.map P) := by
  let B := absent P Q Y
  let Y' := Y ⊓ (U ⊔ B).comap Q
  have hy : Y' ≤ Y := inf_le_left
  have hc : Y' ⊓ ker P = Y ⊓ ker P := by
    refine le_antisymm (inf_le_inf_right _ hy) ?_
    intro x hx
    exact ⟨⟨hx.1,show Q x ∈ U ⊔ B from (show B ≤ U ⊔ B from le_sup_right)
      (show Q x ∈ B from ⟨x,hx,rfl⟩)⟩,hx.2⟩
  have hq : Y'.map Q ≤ U ⊔ B := Submodule.map_le_iff_le_comap.mpr inf_le_right
  have a := restrict_rank_add P Y
  have b := restrict_rank_add P Y'
  have c := restrict_rank_add Q Y
  have d := restrict_rank_add Q Y'
  rw [rk,range_domRestrict] at a b c d
  rw [hc] at b
  have h1 := Submodule.finrank_mono (show T ≤ Y'.map P from hl)
  have h2 := Submodule.finrank_mono (inf_le_inf_right (ker Q) hy)
  have h3 := Submodule.finrank_mono hq
  have h4 := Submodule.finrank_mono (show D ≤ U ⊓ B from le_inf hu hd)
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq U B
  change _ ≤ finrank K B + _ + _
  omega

end Projection

variable (i : Fin n)
abbrev present (K : Type*) [Field K] (i : Fin n) := peel K {i} {i}
abbrev emptyPart (K : Type*) [Field K] (i : Fin n) := peel K {i} ∅

theorem emptyEmpty (x : Sq K (Fin n)) :
    emptyPart K i (emptyPart K i x) = emptyPart K i x := by
  ext S
  by_cases hi : i ∈ S <;> simp [emptyPart,peel_apply,hi]

theorem splitDirection (c x : Sq K (Fin n)) (hc : emptyPart K i c = c) :
    present K i (sqMul (unit K {i} + c) x) =
      emptyPart K i x + sqMul c (present K i x) ∧
    emptyPart K i (sqMul (unit K {i} + c) x) = sqMul c (emptyPart K i x) := by
  have hv (T : Sites n) (ht : ¬Disjoint T {i}) : c T = 0 := by
    rw [← hc]
    exact ite_eq_right ht
  have e (F : Sites n) (h : F ⊆ {i}) :
      peel K {i} F (sqMul c x) = sqMul c (peel K {i} F x) := by
    rw [peelMul h (.inl hv)]
    exact congrArg (fun y ↦ sqMul y (peel K {i} F x)) hc
  unfold present emptyPart
  rw [map_add,LinearMap.add_apply,map_add,map_add,e _ Subset.rfl,e _ (empty_subset _)]
  constructor
  · congr 1
    ext S
    by_cases h : i ∈ S
    · simp [peel_apply,h]
    · simp [peel_apply,h,sqMul_unit_apply,show insert i S \ {i} = S by ext; grind]
  · have hz : peel K {i} ∅ (sqMul (unit K {i}) x) = 0 := by
      ext S
      by_cases h : i ∈ S <;> simp [peel_apply,h,sqMul_unit_apply]
    rw [hz,zero_add]

def repeated (c : Sq K (Fin n)) (x : Sq K (Fin n)) : ℕ → Sq K (Fin n)
  | 0 => x
  | a+1 => sqMul c (repeated c x a)

def multiples (X B : Ambient K n) : ℕ → Ambient K n
  | 0 => B
  | a+1 => Submodule.map₂ sqMul X (multiples X B a)

def accumulated (X B : Ambient K n) (c : Sq K (Fin n)) (j : ℕ) : Ambient K n :=
  Submodule.span K {v | ∃ (m a : ℕ) (x : Sq K (Fin n)), m+a=j ∧
    x ∈ multiples X B m ∧ v = repeated c x a}

variable (Y : ℕ → Ambient K n) (X : Ambient K n) (c : Sq K (Fin n)) {b : ℕ}

def Bpart (i : Fin n) (Y : ℕ → Ambient K n) (j : ℕ) :=
  absent (present K i) (emptyPart K i) (Y j)

theorem propagate (hy : ∀ m < b, Submodule.map₂ sqMul X (Y m) ≤ Y (m+1))
    (m : ℕ) (hm : m ≤ b) : multiples (pure {i} X) (Bpart i Y 0) m ≤ Bpart i Y m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [multiples,Submodule.map₂_le]
    intro w hw x hx
    exact (queryMul (i := i) (mem_singleton_self i) hw
      (Submodule.map₂_le.mp (hy m hm) _ hw.1)).2 x (ih (by omega) hx)

theorem repeatedLift (hy : ∀ m < b, Submodule.map₂ sqMul X (Y m) ≤ Y (m+1))
    (hc : emptyPart K i c = c) (hd : unit K {i} + c ∈ X)
    (m a : ℕ) (h : m+a ≤ b) {x : Sq K (Fin n)} (hx : x ∈ Bpart i Y m) :
    ∃ y ∈ Y (m+a), present K i y =
      (a:K) • repeated c x (a-1) ∧ emptyPart K i y = repeated c x a := by
  induction a with
  | zero =>
    obtain ⟨y,hy,rfl⟩ := hx
    exact ⟨y,hy.1,by rw [Nat.cast_zero,zero_smul]; exact mem_ker.mp hy.2,rfl⟩
  | succ a ih =>
    obtain ⟨y,hm,he,hf⟩ := ih (by omega)
    refine ⟨sqMul (unit K {i}+c) y,Submodule.map₂_le.mp (hy (m+a) h) _ hd _ hm,?_,?_⟩
    · rw [(splitDirection i c y hc).1,hf,he,map_smul,Nat.cast_succ,add_smul,one_smul]
      cases a with
      | zero => simp
      | succ a => rw [Nat.succ_sub_one,Nat.succ_sub_one,add_comm]; rfl
    · rw [(splitDirection i c y hc).2,hf,repeated]

/-- The middle assertion is the quotient statement on every representative. -/
theorem sameDirPow10 [CharZero K] (hj : j < b)
    (hy : ∀ m < b, Submodule.map₂ sqMul X (Y m) ≤ Y (m+1))
    (hc : emptyPart K i c = c) (hd : unit K {i} + c ∈ X) :
    let T := accumulated (pure {i} X) (Bpart i Y 0) c
    let A := (Y (j+1)).map (present K i)
    let V := (Y (j+1)).map (emptyPart K i)
    let B := Bpart i Y (j+1)
    T j ≤ A ∧ (∀ y ∈ Y (j+1), present K i y ∈ T j → emptyPart K i y ∈ T (j+1) ⊔ B) ∧
      finrank K V + finrank K (multiples (pure {i} X) (Bpart i Y 0) (j+1)) + finrank K (T j)
        ≤ finrank K B + finrank K (T (j+1)) + finrank K A := by
  intro T A V B
  have hl : T j ≤ ((Y (j+1)) ⊓ (T (j+1) ⊔ B).comap (emptyPart K i)).map (present K i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,a,x,rfl,hx,rfl⟩
    obtain ⟨y,hy',hp,hq⟩ := repeatedLift i Y X c hy hc hd m (a+1) hj
      (propagate i Y X hy m (by omega) hx)
    have hn : (↑(a+1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hu : emptyPart K i y ∈ T (m+a+1) := by
      rw [hq]
      exact Submodule.subset_span ⟨m,a+1,x,rfl,hx,rfl⟩
    refine ⟨(↑(a+1) : K)⁻¹ • y,Submodule.smul_mem _ _ ⟨hy',?_⟩,?_⟩
    · exact show emptyPart K i y ∈ T (m+a+1) ⊔ B from
        (show T (m+a+1) ≤ T (m+a+1) ⊔ B from le_sup_left) hu
    · rw [map_smul,hp,Nat.add_sub_cancel,inv_smul_smul₀ hn]
  refine ⟨hl.trans (Submodule.map_mono inf_le_left), ?_, ?_⟩
  · intro y hy' ht
    obtain ⟨z,hz,e⟩ := hl ht
    have hu : emptyPart K i (y-z) ∈ B :=
      ⟨y-z,⟨(Y _).sub_mem hy' hz.1, mem_ker.mpr (by rw [map_sub,e,sub_self])⟩,rfl⟩
    rw [map_sub] at hu
    exact (sub_add_cancel (emptyPart K i y) (emptyPart K i z)) ▸
      (T (j+1) ⊔ B).add_mem ((show B ≤ T (j+1) ⊔ B from le_sup_right) hu) hz.2
  · apply projectionBound (present K i) (emptyPart K i) (Y (j+1)) (T j) (T (j+1)) _
      (propagate i Y X hy _ hj) _ hl
    intro x hx
    exact Submodule.subset_span ⟨j+1,0,x,rfl,hx,rfl⟩

end PermExit1.F3
