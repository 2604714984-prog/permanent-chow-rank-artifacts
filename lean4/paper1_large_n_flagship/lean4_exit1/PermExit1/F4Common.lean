module

public import PermExit1.F4Off

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

variable [CharZero K]

omit [CharZero K] in
theorem test_extend (j k : Fin n) (f : SigmaN n → K)
    (h : ∀ w : Fin n → Fin n, ∑ s, f s * tailProd j k s (fun l => spot K (w l)) = 0)
    (x : Fin n → Fin n → K) : ∑ s, f s * tailProd j k s x = 0 := by
  let I := ↥(rest j k)
  let ext := fun (w : I → Fin n) (l : Fin n) => if hl : l ∈ rest j k then w ⟨l,hl⟩ else j
  have e (s) : tailProd j k s x =
      ∑ w : I → Fin n, tailProd j k s (fun l => spot K (ext w l)) * ∏ l : I, x l (w l) := by
    unfold tailProd
    rw [← prod_attach]
    change (∏ l : I, ∑ a, rowSign K s a * x l a) = _
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [prod_mul_distrib,← prod_attach (rest j k)]
    simp [I,ext]
  simp_rw [e,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_eq_zero fun w _ => by rw [← sum_mul,h,zero_mul]

def gap (s : SigmaN n) (h : Repl K n) (z j a : Fin n) :=
  ratio s h j a - ratio s h j z

theorem gap_const (n3 : 3 ≤ n) (h : SigmaN n → Repl K n) (hz : Vanish h)
    (z a : Fin n) (s t : SigmaN n) (j : Fin n) :
    gap s (h s) z j a = gap t (h t) z j a := by
  apply sub_eq_zero.mp
  apply three_zero n3 (fun l => gap s (h s) z l a - gap t (h t) z l a)
  intro l k lk
  have hc := pair_constant (K := K) n3 l k lk
    (fun u => gap u (h u) z l a + gap u (h u) z k a) (by
      intro x
      apply test_extend l k (fun u => signWeight K u * (gap u (h u) z l a + gap u (h u) z k a)) _ x
      intro w
      have he := congrArg₂ (· - ·)
        (grid_zero h hz (fun i => spot K (twoWord l k a a w i)))
        (grid_zero h hz (fun i => spot K (twoWord l k z z w i)))
      rw [sub_self,← sum_sub_distrib] at he
      rw [← he]
      refine sum_congr rfl fun u _ => ?_
      rw [pair_word _ _ lk _ _ _ _ _ (off_zero n3 h hz u),
        pair_word _ _ lk _ _ _ _ _ (off_zero n3 h hz u),rowSign_sq,rowSign_sq]
      unfold gap
      ring) s t
  linear_combination hc

theorem gap_column (n3 : 3 ≤ n) (h : SigmaN n → Repl K n) (hz : Vanish h)
    (z : Fin n) (z0 : z.val = 0) (a : Fin n) (s : SigmaN n) (j k : Fin n) :
    gap s (h s) z j a = gap s (h s) z k a := by
  by_cases jk : j = k
  · rw [jk]
  by_cases az : a = z
  · simp [gap,az]
  have an : a.val ≠ 0 := fun e => az (Fin.ext (e.trans z0.symm))
  have hc := pair_constant (K := K) n3 j k jk
    (fun u => (gap u (h u) z j a - gap u (h u) z k a) * rowSign K u a) (by
      intro x
      apply test_extend j k (fun u => signWeight K u *
        ((gap u (h u) z j a - gap u (h u) z k a) * rowSign K u a)) _ x
      intro w
      have he := congrArg₂ (· - ·)
        (grid_zero h hz (fun i => spot K (twoWord j k a z w i)))
        (grid_zero h hz (fun i => spot K (twoWord j k z a w i)))
      rw [sub_self,← sum_sub_distrib] at he
      rw [← he]
      refine sum_congr rfl fun u _ => ?_
      rw [pair_word _ _ jk _ _ _ _ _ (off_zero n3 h hz u),
        pair_word _ _ jk _ _ _ _ _ (off_zero n3 h hz u),Char.sign_first K u z z0]
      unfold gap
      ring) (flipRow a s) s
  rw [gap_const n3 h hz z a _ s j,gap_const n3 h hz z a _ s k,rowSign_flip,
    ite_eq_right an,ite_eq_left rfl,one_mul,neg_one_mul,mul_neg] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp (neg_eq_self.mp hc)).resolve_right (sign_ne K s a))

end PermExit1.F4_Chi.Kernel
