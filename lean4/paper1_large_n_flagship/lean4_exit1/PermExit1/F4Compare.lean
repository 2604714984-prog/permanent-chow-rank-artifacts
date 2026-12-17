module

public import PermExit1.F4Dual

set_option maxHeartbeats 480000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem pairVal_cell (x y : Cell n → K) (g h : Cell n) :
    pairVal x y (cellPair K g h) = x g * y h + y g * x h := by
  simp [pairVal,pair_act,pderiv_linear,mul_comm,add_comm]

theorem pairVal_sub (x y : Cell n → K) (q r : Op K n 2) :
    pairVal x y (q-r) = pairVal x y q - pairVal x y r := by
  simp [pairVal]

variable [CharZero K]

theorem rect_mem (o : Bool) (a b j k : Fin n) (hn : 2 ≤ n) :
    cellPair K (pos o a j) (pos o b k) - cellPair K (pos o a k) (pos o b j) ∈
      J_phys K n hn := by
  cases o
  · exact (mem_Ann _ hn _).mpr (rectangle_ann a b j k)
  · have he : cellPair K (k,a) (j,b) = cellPair K (j,b) (k,a) := Subtype.ext (mul_comm _ _)
    change cellPair K (j,a) (k,b) - cellPair K (k,a) (j,b) ∈ _
    rw [he]
    exact (mem_Ann _ hn _).mpr (rectangle_ann j k a b)

theorem sym_equal (x y u v : Fin n → K)
    (h : ∀ i j, x i * y j + y i * x j = u i * v j + v i * u j) :
    symPair K x y = symPair K u v := by
  let f := Pi.basisFun K (Fin n)
  have e (r t : Fin n → K) :
      ∑ i, ∑ j, (r i * t j + t i * r j) • symPair K (f i) (f j) =
        (2 : K) • symPair K r t := by
    have he (r t : Fin n → K) : ∑ i, ∑ j, (r i * t j) • symPair K (f i) (f j) =
        symPair K r t := by
      conv_rhs => rw [← f.sum_repr r,← f.sum_repr t]
      simp only [f,Pi.basisFun_repr,map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
        Finset.smul_sum,smul_smul]
      rw [sum_comm]
      simp_rw [mul_comm (r _) (t _)]
    simp only [add_smul,sum_add_distrib,he]
    rw [symPair_comm (K := K) t r,two_smul]
  apply smul_right_injective (SymSquare K (Fin n → K)) (by norm_num : (2 : K) ≠ 0)
  dsimp only
  rw [← e,← e]
  simp_rw [h]

namespace Alignment
variable {L : ι → Parent K n} {n3 : 3 ≤ n} {D : Finset ι} (A : Alignment L n3 D)

def proj (i : D) (a b j : Fin n) := A.slot i b (pos A.o a j)

omit [CharZero K] in
theorem base_proj (i : D) (b j) : A.proj i A.a b j = A.u b j := by
  simp [proj,slot,A.axis]

omit [CharZero K] in
theorem proj_eq (i : D) (a b j) : A.slot i b (pos A.o a j) = A.proj i a b j := rfl

theorem compare (i k : D) (a : Fin n) :
    F4_T.T.PairSym A.u (fun b => A.proj i a b - A.proj k a b) := by
  intro b c bc
  constructor
  · intro j l
    have h := A.equal i k bc (rect_mem A.o A.a a j l (by omega))
    simp only [pairVal_sub,pairVal_cell,proj_eq,base_proj] at h
    simp only [Pi.sub_apply]
    linear_combination h
  · intro j
    have h := A.equal i k bc (q := cellPair K (pos A.o A.a j) (pos A.o a j))
      ((mem_Ann _ _ _).mpr (axis_ann _ _ (by cases A.o <;> simp [pos])))
    simp only [pairVal_cell,proj_eq,base_proj] at h
    simp only [Pi.sub_apply]
    linear_combination h

theorem symSame (i k : D) (a b c : Fin n) (bc : b ≠ c) :
    symPair K (A.proj i a b) (A.proj i a c) = symPair K (A.proj k a b) (A.proj k a c) := by
  apply sym_equal
  intro j l
  have h := A.equal i k bc (q := cellPair K (pos A.o a j) (pos A.o a l))
    ((mem_Ann _ _ _).mpr (axis_ann _ _ (by cases A.o <;> simp [pos])))
  simp only [pairVal_cell] at h
  exact h

theorem variation (sp : Span L n3 D) (a : Fin n) (ha : a ≠ A.a) :
    ∃ i b j, A.proj i a b j ≠ A.proj A.ref a b j := by
  by_contra! h
  let z : Fin n := ⟨0,by omega⟩
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp A.inv
    (fun b => A.proj A.ref a b z)
  have he : dir K A.o a (Pi.single z 1) - dir K A.o A.a x = 0 := by
    apply span_detect L n3 D sp
    intro k hk t
    let i : D := ⟨k,hk⟩
    obtain ⟨b,rfl⟩ := (A.π i).surjective t
    rw [Submodule.coe_sub,map_sub,Pi.sub_apply,dir_read,dir_read,row_single,sub_eq_zero]
    have hb := h i b z
    rw [proj,slot,Pi.smul_apply,smul_eq_mul,← congrFun hx b] at hb
    have hc := congrArg ((A.r i b : K) * ·) hb
    rw [mul_inv_cancel_left₀ (A.r i b).ne_zero] at hc
    change L i (A.π i b) _ = row (L i) _ _ _ _
    rw [hc,row_apply,row_apply,mul_sum]
    exact sum_congr rfl fun l _ => by rw [A.axis,A.basis,mul_left_comm]
  have hc := congrArg (fun q : Op K n 1 => q.val.coeff (Finsupp.single (pos A.o a z) 1))
    (sub_eq_zero.mp he)
  simp only [dir_coeff,ite_eq_right ha.symm,Pi.single_eq_same] at hc
  exact one_ne_zero hc

theorem vary (sp : Span L n3 D) (a : Fin n) (ha : a ≠ A.a) :
    ∃ (t : D → K) (i : D), t i ≠ 0 ∧ (∀ k b, A.proj k a b = A.proj A.ref a b + t k • A.u b)
      ∧ F4_T.T.Monomial A.u := by
  choose t ht using fun i : D => F4_T.T.thirdIndex n3 A.u _ (A.compare i A.ref a)
  obtain ⟨i,b,j,hne⟩ := A.variation sp a ha
  have he (k b) : A.proj k a b = A.proj A.ref a b + t k • A.u b :=
    (sub_eq_iff_eq_add'.mp ((ht k).1 b))
  have hn : t i ≠ 0 := by
    intro hz
    exact hne (by rw [he i b,hz,zero_smul,add_zero])
  exact ⟨t,i,hn,he,(ht i).2 hn⟩

end Alignment
end PermExit1.F4_0
