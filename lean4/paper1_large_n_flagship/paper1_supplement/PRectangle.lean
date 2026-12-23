import PExamples
import PSlotExamples

/-!
Example 4. For any two distinct rows and two distinct columns of the
four by four permanent, use the four coordinate forms at the corners.
The first two are opposite and the last two are opposite.
-/
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1800
namespace Paper1.Rectangle
open PermExit1 PermExit1.F4_0 MvPolynomial Module Finset Paper1.SlotExamples
universe u
variable (K : Type u) [Field K]

private def bit (a i : Fin 4) : K := if i = a then 1 else 0
private def atom (a b : Fin 4) : Cell 4 → K := fun g => bit K a g.1 * bit K b g.2

def cells (a b c d : Fin 4) : Parent K 4 :=
  ![atom K a c, atom K b d, atom K a d, atom K b c]

theorem coordinates (a b c d : Fin 4) :
    (linear K 4 (cells K a b c d 0)).val = X (a,c) ∧
    (linear K 4 (cells K a b c d 1)).val = X (b,d) ∧
    (linear K 4 (cells K a b c d 2)).val = X (a,d) ∧
    (linear K 4 (cells K a b c d 3)).val = X (b,c) := by
  simp [cells,linear_apply,atom,bit,Fintype.sum_prod_type,ite_smul]

private def switch (a b i k : Fin 4) : K :=
  bit K a i * bit K b k + bit K b i * bit K a k

private theorem switch_symm (a b i k : Fin 4) :
    switch K a b i k = switch K a b k i := by
  unfold switch
  ring

private theorem switch_diag {a b : Fin 4} (ne : a ≠ b) (i : Fin 4) :
    switch K a b i i = 0 := by
  by_cases h : i = a
  · simp [switch,bit,h,ne]
  · simp [switch,bit,h]

private def diagonals (a b c d : Fin 4) : Op K 4 2 →ₗ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ : Pair => K) p01 +
    LinearMap.proj (R := K) (φ := fun _ : Pair => K) p23).comp
    (phi (cells K a b c d) 2 (by decide))

private theorem diagonal_value (a b c d i j k l : Fin 4) :
    diagonals K a b c d (cellPair K (i,j) (k,l)) =
      switch K a b i k * switch K c d j l := by
  simp only [diagonals,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.proj_apply]
  rw [pair_read _ _ p01 (a:=0) (b:=1) (by decide) rfl,
      pair_read _ _ p23 (a:=2) (b:=3) (by decide) rfl, pairVal_cell, pairVal_cell]
  simp [cells,atom,switch]
  ring

variable {a b c d : Fin 4} (rows : a ≠ b) (cols : c ≠ d)

include rows cols in
private theorem diagonal_zero [CharZero K] (q : Op K 4 2) (hq : q ∈ J_phys K 4 (by decide)) :
    phi (cells K a b c d) 2 (by decide) q p01 +
    phi (cells K a b c d) 2 (by decide) q p23 = 0 := by
  have inc : J_phys K 4 (by decide) ≤ LinearMap.ker (diagonals K a b c d) := by
    rw [(target_ann K 4 (by decide)).2]
    apply Submodule.span_le.mpr
    rintro _ (⟨⟨i,j⟩,⟨k,l⟩,ha,rfl⟩ | ⟨i,k,j,l,_,_,rfl⟩)
    · change i = k ∨ j = l at ha
      rw [SetLike.mem_coe,LinearMap.mem_ker,diagonal_value]
      rcases ha with rfl|rfl <;> simp [switch_diag K rows, switch_diag K cols]
    · rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,diagonal_value,diagonal_value,
        switch_symm K c d l j,sub_self]
  exact LinearMap.mem_ker.mp (inc hq)

variable {K}

def six (v : Two K) : Layer K := (v p01,v p02,v p03,v p12,v p13,v p23)

omit [Field K] in
theorem six_injective : Function.Injective (six (K := K)) := by
  intro v u h
  simp only [six,Prod.mk.injEq] at h
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := h
  funext S
  rcases pair_cases S with e|e|e|e|e|e
  · rw [show S = p01 from Subtype.ext e]; exact h01
  · rw [show S = p02 from Subtype.ext e]; exact h02
  · rw [show S = p03 from Subtype.ext e]; exact h03
  · rw [show S = p12 from Subtype.ext e]; exact h12
  · rw [show S = p13 from Subtype.ext e]; exact h13
  · rw [show S = p23 from Subtype.ext e]; exact h23

/-- Four repeated-axis quadrics and one rectangle difference. -/
private def witnesses (a b c d : Fin 4) (x y z u t : K) : Op K 4 2 :=
  x • cellPair K (a,c) (a,d) + y • cellPair K (a,c) (b,c) +
  z • cellPair K (b,d) (a,d) + u • cellPair K (b,d) (b,c) +
  t • (cellPair K (a,c) (b,d) - cellPair K (a,d) (b,c))

private theorem witnesses_mem [CharZero K] (a b c d : Fin 4) (x y z u t : K) :
    witnesses a b c d x y z u t ∈ J_phys K 4 (by decide) := by
  let J := J_phys K 4 (by decide)
  have s1 : cellPair K (a,c) (a,d) ∈ J := (mem_Ann _ _ _).mpr (axis_ann _ _ (.inl rfl))
  have s2 : cellPair K (a,c) (b,c) ∈ J := (mem_Ann _ _ _).mpr (axis_ann _ _ (.inr rfl))
  have s3 : cellPair K (b,d) (a,d) ∈ J := (mem_Ann _ _ _).mpr (axis_ann _ _ (.inr rfl))
  have s4 : cellPair K (b,d) (b,c) ∈ J := (mem_Ann _ _ _).mpr (axis_ann _ _ (.inl rfl))
  have r : cellPair K (a,c) (b,d) - cellPair K (a,d) (b,c) ∈ J :=
    (mem_Ann _ _ _).mpr (rectangle_ann a b c d)
  exact J.add_mem (J.add_mem (J.add_mem (J.add_mem (J.smul_mem x s1) (J.smul_mem y s2))
    (J.smul_mem z s3)) (J.smul_mem u s4)) (J.smul_mem t r)

include rows cols

private theorem witnesses_read (x y z u t : K) :
    six (phi (cells K a b c d) 2 (by decide) (witnesses a b c d x y z u t)) =
      (t,x,y,z,u,-t) := by
  simp only [witnesses,map_add,map_smul,map_sub]
  simp only [six,Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
  simp only [
    pair_read _ _ p01 (a:=0) (b:=1) (by decide) rfl,
    pair_read _ _ p02 (a:=0) (b:=2) (by decide) rfl,
    pair_read _ _ p03 (a:=0) (b:=3) (by decide) rfl,
    pair_read _ _ p12 (a:=1) (b:=2) (by decide) rfl,
    pair_read _ _ p13 (a:=1) (b:=3) (by decide) rfl,
    pair_read _ _ p23 (a:=2) (b:=3) (by decide) rfl]
  simp [pairVal_cell,cells,atom,bit,rows,cols,Ne.symm rows,Ne.symm cols]

variable [CharZero K]

/-- In the fixed order 12, 13, 14, 23, 24, 34, the five-parameter
description equals the physical image exactly. -/
theorem physical_image (x : Layer K) :
    inJ x ↔ ∃ v ∈ J_i (cells K a b c d) (by decide), six v = x := by
  constructor
  · rintro ⟨x,y,z,u,t,rfl⟩
    exact ⟨_,⟨_,witnesses_mem a b c d x y z u t,rfl⟩,witnesses_read rows cols x y z u t⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    let v := phi (cells K a b c d) 2 (by decide) q
    have hz : v p23 = -v p01 := eq_neg_of_add_eq_zero_left
      ((add_comm _ _).trans (diagonal_zero K rows cols q hq))
    refine ⟨v p02,v p03,v p12,v p13,v p01,?_⟩
    change (v p01,v p02,v p03,v p12,v p13,v p23) = _
    rw [hz]

theorem mem_iff (v : Two K) :
    v ∈ J_i (cells K a b c d) (by decide) ↔ inJ (six v) := by
  rw [physical_image rows cols]
  exact ⟨fun h => ⟨v,h,rfl⟩,by
    rintro ⟨u,hu,he⟩
    exact six_injective he ▸ hu⟩

/-- The noncommutation in Example 4 with both operations applied
to the image of the actual annihilator. -/
theorem deletion (K : Type u) [Field K] [CharZero K] :
    let J := J_i (cells K a b c d) (by decide)
    (∀ v ∈ J, avoidOne (six v) → dropTwo (six v) = 0) ∧
    ∃ v ∈ J, six v = (1,0,0,0,0,-1) ∧ avoidOne (dropTwo (six v)) ∧
      dropTwo (six v) ≠ 0 ∧
      ¬∃ u ∈ J, avoidOne (six u) ∧ dropTwo (six u) = dropTwo (six v) := by
  intro J
  refine ⟨fun v hv ha => (restrict_first _ ((mem_iff rows cols v).mp hv) ha).2,?_⟩
  obtain ⟨hj,ha,hz,hn⟩ := project_first K
  obtain ⟨v,hv,e⟩ := (physical_image rows cols _).mp hj
  refine ⟨v,hv,e,?_⟩
  rw [e]
  refine ⟨ha,hz,?_⟩
  rintro ⟨u,hu,hu',he⟩
  exact hn ⟨six u,(mem_iff rows cols u).mp hu,hu',he⟩

end Paper1.Rectangle
