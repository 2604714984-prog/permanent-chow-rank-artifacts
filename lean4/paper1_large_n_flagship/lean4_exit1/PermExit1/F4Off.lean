module

public import PermExit1.F4Expand

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def Vanish (h : SigmaN n → Repl K n) : Prop :=
  ∑ s, signWeight K s • expand s (h s) = 0

def OffColumnZero (h : Repl K n) := ∀ j k, j ≠ k → ∀ a, h j (a,k) = 0

theorem quadratic_zero [CharZero K] (n3 : 3 ≤ n) (u : SigmaN n → Fin n → K)
    (h : ∀ v s t, dot (u s) v * col s v = dot (u t) v * col t v)
    (s : SigmaN n) (a : Fin n) : u s a = 0 := by
  let x := fun i => u s i * rowSign K s i
  suffices x a = 0 from (mul_eq_zero.mp this).resolve_right (sign_ne K s a)
  apply three_zero n3 x
  intro b c bc
  let v := rowSign K s b • spot K b + rowSign K s c • spot K c
  have eq (t : SigmaN n) :
      col t v = rowSign K t b * rowSign K s b + rowSign K t c * rowSign K s c := by
    simp [col,v,spot,mul_add,sum_add_distrib]
  have hd : dot (u s) v = x b + x c := by simp [dot,v,spot,mul_add,sum_add_distrib,x]
  have hz : col (flipRow b s) v = 0 := by
    rw [eq,rowSign_flip,rowSign_flip,ite_eq_right bc.symm,ite_eq_left rfl]
    split <;> simp [rowSign_sq]
  have he := h v s (flipRow b s)
  rw [hz,mul_zero,hd,eq,rowSign_sq,rowSign_sq] at he
  exact (mul_eq_zero.mp he).resolve_right (by norm_num)

theorem grid_zero (h : SigmaN n → Repl K n) (hz : Vanish h) (x : Fin n → Fin n → K) :
    ∑ s, signWeight K s * atGrid x (expand s (h s)) = 0 := by
  simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg (atGrid x) hz

theorem off_zero [CharZero K] (n3 : 3 ≤ n) (h : SigmaN n → Repl K n) (hz : Vanish h)
    (s : SigmaN n) : OffColumnZero (h s) := by
  intro j k jk
  apply quadratic_zero n3 (fun t a => h t j (a,k))
  intro v
  apply pair_constant n3 j k jk
  intro x
  have he := congrArg₂ (· + ·) (grid_zero h hz (pairGrid x j k 0 v))
    (grid_zero h hz (pairGrid x j k 0 (-v)))
  simp only [← sum_add_distrib,← mul_add,off_test j k jk,add_zero] at he
  apply mul_left_cancel₀ (by norm_num : (2 : K) ≠ 0)
  rw [mul_zero,mul_sum,← he]
  exact sum_congr rfl fun s _ => by ring

def ratio (s : SigmaN n) (h : Repl K n) (j a : Fin n) := h j (a,j) * rowSign K s a

theorem at_word (s : SigmaN n) (h : Repl K n) (ho : OffColumnZero h)
    (w : Fin n → Fin n) :
    atGrid (fun l => spot K (w l)) (expand s h) =
    (∑ j, ratio s h j (w j)) * ∏ l, rowSign K s (w l) := by
  rw [at_expand,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hr : replaceVal (h j) (fun l => spot K (w l)) = h j (w j,j) := by
    rw [replaceVal,sum_eq_single j]
    · simp [dot,spot]
    · intro k _ hk; simp [dot,ho j k hk.symm]
    · simp
  rw [hr,← mul_prod_erase _ _ (mem_univ j)]
  simp only [holes,col_spot,ratio,mul_assoc,← mul_assoc (rowSign K s (w j))
    (rowSign K s (w j)),rowSign_sq,one_mul]

def twoWord (j k a b : Fin n) (w : Fin n → Fin n) :=
  fun l => if l = j then a else if l = k then b else w l

theorem pair_word (j k : Fin n) (jk : j ≠ k) (a b : Fin n) (w : Fin n → Fin n)
    (s : SigmaN n) (h : Repl K n) (ho : OffColumnZero h) :
    atGrid (fun l => spot K (twoWord j k a b w l)) (expand s h) =
    (ratio s h j a + ratio s h k b + ∑ l ∈ rest j k, ratio s h l (w l)) *
    (rowSign K s a * rowSign K s b) * tailProd j k s (fun l => spot K (w l)) := by
  rw [at_word s h ho,← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ _ (show k ∈ univ.erase j by simp [jk.symm]),
    ← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ _ (show k ∈ univ.erase j by simp [jk.symm])]
  have he (l) (hl : l ∈ rest j k) : twoWord j k a b w l = w l := by
    simp [twoWord,(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]
  rw [show (univ.erase j).erase k = rest j k from rfl]
  rw [sum_congr (s₂ := rest j k) rfl (fun l hl => congrArg (ratio s h l) (he l hl)),
    prod_congr (s₂ := rest j k) rfl (fun l hl => congrArg (rowSign K s) (he l hl))]
  simp [tailProd,twoWord,jk.symm,add_assoc,mul_assoc]

end PermExit1.F4_Chi.Kernel
