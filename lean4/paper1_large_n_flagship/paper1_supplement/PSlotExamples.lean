import PSlotExamplesA

/-! Failure mode B. Four independent factors in the upper left square.
The proof uses the actual physical annihilator of the four-by-four permanent. -/
noncomputable section
namespace Paper1.SlotExamples
open PermExit1 PermExit1.F4_0 MvPolynomial Module Finset

universe u
variable (K : Type u) [Field K]

private def bit (a i : Fin 4) : K := if i = a then 1 else 0
private def atom (a b : Fin 4) : Cell 4 → K := fun g => bit K a g.1 * bit K b g.2

/-- Slot order (A+B, C+D, A-B, C-D) with A=X₁₁, B=X₁₂, C=X₂₂, D=X₂₁. -/
def corner : Parent K 4 :=
  ![atom K 0 0 + atom K 0 1, atom K 1 1 + atom K 1 0,
    atom K 0 0 - atom K 0 1, atom K 1 1 - atom K 1 0]

private theorem atom_linear (i j : Fin 4) :
    (linear K 4 (atom K i j)).val = X (i,j) := by
  simp [linear_apply,atom,bit,Fintype.sum_prod_type,ite_smul]

def squarePerm : Hom K 4 2 :=
  cellPair K (0,0) (1,1) + cellPair K (0,1) (1,0)

def p01 : Pair := ⟨{0,1}, by decide⟩
def p02 : Pair := ⟨{0,2}, by decide⟩
def p03 : Pair := ⟨{0,3}, by decide⟩
def p12 : Pair := ⟨{1,2}, by decide⟩
def p13 : Pair := ⟨{1,3}, by decide⟩
def p23 : Pair := ⟨{2,3}, by decide⟩

theorem corner_identity :
    pairWord (corner K) p01 + pairWord (corner K) p23 = (2 : K) • (squarePerm K).val := by
  rw [show (squarePerm K).val = X (0,0)*X (1,1) + X (0,1)*X (1,0) from rfl]
  simp [pairWord,subprod,p01,p23,corner,atom_linear,two_smul]
  ring

private def switch (i k : Fin 4) : K :=
  bit K 0 i * bit K 1 k + bit K 1 i * bit K 0 k

private theorem switch_symm (i k : Fin 4) : switch K i k = switch K k i := by
  unfold switch
  ring

private theorem switch_self (i : Fin 4) : switch K i i = 0 := by
  fin_cases i <;> simp [switch,bit]

private def readSum : Op K 4 2 →ₗ[K] K :=
  (LinearMap.proj (R := K) (φ := fun _ : Pair => K) p01 +
    LinearMap.proj (R := K) (φ := fun _ : Pair => K) p23).comp
    (phi (corner K) 2 (by decide))

private theorem readSum_cell (i j k l : Fin 4) :
    readSum K (cellPair K (i,j) (k,l)) = 2 * switch K i k * switch K j l := by
  simp only [readSum,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.proj_apply]
  rw [pair_read _ _ p01 (a:=0) (b:=1) (by decide) rfl,
      pair_read _ _ p23 (a:=2) (b:=3) (by decide) rfl, pairVal_cell, pairVal_cell]
  simp [corner,atom,switch]
  ring

variable [CharZero K]

/-- A codimension-one constraint on the labelled pair readings. -/
theorem corner_relation (q : Op K 4 2) (hq : q ∈ J_phys K 4 (by decide)) :
    phi (corner K) 2 (by decide) q p01 + phi (corner K) 2 (by decide) q p23 = 0 := by
  have inc : J_phys K 4 (by decide) ≤ LinearMap.ker (readSum K) := by
    rw [(target_ann K 4 (by decide)).2]
    apply Submodule.span_le.mpr
    rintro _ (⟨⟨i,j⟩,⟨k,l⟩,ha,rfl⟩ | ⟨i,k,j,l,_,_,rfl⟩)
    · change i = k ∨ j = l at ha
      rw [SetLike.mem_coe,LinearMap.mem_ker,readSum_cell]
      rcases ha with rfl|rfl <;> simp [switch_self]
    · rw [SetLike.mem_coe,LinearMap.mem_ker,map_sub,readSum_cell,readSum_cell,
        switch_symm K l j,sub_self]
  exact LinearMap.mem_ker.mp (inc hq)

theorem corner_board : (squarePerm K).val ∈ D2 (target K 4).val := by
  have hb : squarePerm K ∈ LinearMap.range (polarMap (target K 4) 2 (by decide)) := by
    apply (mem_board_iff (by decide) (by decide) _).mpr
    intro q hq
    have hz := corner_relation K q hq
    change constantCoeff (act q.val (pairWord (corner K) p01)) +
      constantCoeff (act q.val (pairWord (corner K) p23)) = 0 at hz
    rw [← map_add,← map_add,corner_identity,map_smul,constantCoeff_smul,smul_eq_mul] at hz
    have h₀ := (mul_eq_zero.mp hz).resolve_left (by norm_num)
    have homog : act q.val (squarePerm K).val ∈ homogeneousSubmodule (Cell 4) K 0 :=
      act_homogeneous le_rfl q (squarePerm K)
    rw [homogeneousSubmodule_zero,Submodule.mem_one] at homog
    obtain ⟨c,hc⟩ := homog
    change C c = _ at hc
    rw [← hc,constantCoeff_C] at h₀
    rw [← hc,h₀,map_zero]
  obtain ⟨a,ha⟩ := hb
  rw [second_eq]
  exact ⟨a,congrArg Subtype.val ha⟩

theorem corner_independent : LinearIndependent K (corner K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  have a := congrFun hw (0,0)
  have b := congrFun hw (0,1)
  have c := congrFun hw (1,1)
  have d := congrFun hw (1,0)
  simp [Fin.sum_univ_four,corner,atom,bit] at a b c d
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [mul_zero]
  fin_cases t
  · change 2 * w 0 = 0
    linear_combination a+b
  · change 2 * w 1 = 0
    linear_combination c+d
  · change 2 * w 2 = 0
    linear_combination a-b
  · change 2 * w 3 = 0
    linear_combination c-d

theorem corner_proper : J_i (corner K) (by decide) ≠ ⊤ := by
  intro he
  have hm : (fun _ : Pair => (1:K)) ∈ J_i (corner K) (by decide) := by rw [he]; trivial
  obtain ⟨q,hq,h⟩ := hm
  have hz := corner_relation K q hq
  rw [h] at hz
  norm_num at hz

/- Five physical quadrics. Four derivatives repeat an axis and the fifth
is the rectangle difference. -/
private def witnesses : Fin 5 → Op K 4 2 :=
  ![cellPair K (0,0) (0,0), cellPair K (1,1) (1,1),
    cellPair K (0,0) (1,0), cellPair K (0,1) (1,1),
    cellPair K (0,0) (1,1) - cellPair K (0,1) (1,0)]

private theorem witnesses_mem (t : Fin 5) : witnesses K t ∈ J_phys K 4 (by decide) := by
  apply (mem_Ann _ _ _).mpr
  fin_cases t
  · exact axis_ann (0,0) (0,0) (.inl rfl)
  · exact axis_ann (1,1) (1,1) (.inl rfl)
  · exact axis_ann (0,0) (1,0) (.inr rfl)
  · exact axis_ann (0,1) (1,1) (.inr rfl)
  · exact rectangle_ann 0 1 0 1

private def witnessRead (t : Fin 5) : Two K := phi (corner K) 2 (by decide) (witnesses K t)

set_option maxHeartbeats 1200000 in
private theorem witness_independent : LinearIndependent K (witnessRead K) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  have at_pair (S : Pair) (i j : Fin 4) (ne : i ≠ j) (e : S.val = {i,j}) :
      ∑ r, w r * pairVal (corner K i) (corner K j) (witnesses K r) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,witnessRead,
      pair_read _ _ S ne e] using congrFun hw S
  have a := at_pair p02 0 2 (by decide) rfl
  have b := at_pair p13 1 3 (by decide) rfl
  have c := at_pair p01 0 1 (by decide) rfl
  have d := at_pair p03 0 3 (by decide) rfl
  have e := at_pair p12 1 2 (by decide) rfl
  simp [Fin.sum_univ_five, witnesses, pairVal_sub, pairVal_cell, corner, atom, bit] at a b c d e
  apply mul_left_cancel₀ (show (4 : K) ≠ 0 by norm_num)
  rw [mul_zero]
  fin_cases t
  · change 4 * w 0 = 0
    rw [a,mul_zero]
  · change 4 * w 1 = 0
    rw [b,mul_zero]
  · change 4 * w 2 = 0
    linear_combination 2*c-d+e
  · change 4 * w 3 = 0
    linear_combination 2*c+d-e
  · change 4 * w 4 = 0
    linear_combination d+e

theorem corner_dim : finrank K (J_i (corner K) (by decide)) = 5 := by
  let J := J_i (corner K) (by decide)
  let v : Fin 5 → J := fun t => ⟨witnessRead K t, witnesses K t,witnesses_mem K t,rfl⟩
  have hi : LinearIndependent K v := LinearIndependent.of_comp J.subtype (witness_independent K)
  have lo : 5 ≤ finrank K J := by simpa using hi.fintype_card_le_finrank
  have lt : J < ⊤ := lt_of_le_of_ne le_top (corner_proper K)
  have up := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top,layer_finrank] at up
  change finrank K J < 6 at up
  change finrank K J = _
  omega

theorem corner_ranks : LinearIndependent K (corner K) ∧
    finrank K (D2 (term (corner K)).val) = 6 ∧
    finrank K (J_i (corner K) (by decide)) = 5 :=
  ⟨corner_independent K, second_rank _ (corner_independent K), corner_dim K⟩

end Paper1.SlotExamples
