module

public import PermExit1.F4Pair
public import PermExit1.F4Normalize

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Kernel
open Finset Module LinearMap PermExit1.F4_0 MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def factor (K : Type u) [Field K] (s : SigmaN n) (j : Fin n) : Poly K n :=
  ∑ a, rowSign K s a • X (a,j)

def omitCol (K : Type u) [Field K] (s : SigmaN n) (j : Fin n) :=
  ∏ k ∈ univ.erase j, factor K s k

theorem factor_mul (K : Type u) [Field K] (s : SigmaN n) (j : Fin n) :
    factor K s j * omitCol K s j = base K s :=
  mul_prod_erase _ (factor K s) (mem_univ j) |>.trans (base_eq K s).symm

theorem factor_deriv (K : Type u) [Field K] (s : SigmaN n) (a j : Fin n) :
    pderiv (a,j) (base K s) = rowSign K s a • omitCol K s j := by
  let P := signParent s (fun _ => (1 : Kˣ)) false
  have hp (k : Fin n) : (linear K n (P k)).val = factor K s k := by
    simp [linear_apply,Fintype.sum_prod_type,P,signParent,ite_smul,factor]
  change pderiv (a,j) (subprod P univ).val = _
  rw [subprod_derivative,sum_eq_single j]
  · simp only [subprod,hp]
    simp [P,signParent,omitCol]
  · intro b _ hb; simp [P,signParent,hb.symm]
  · simp

abbrev Repl (K : Type u) (n : ℕ) := Fin n → Cell n → K

def expand (s : SigmaN n) (h : Repl K n) : Poly K n :=
  ∑ j, (linear K n (h j)).val * omitCol K s j

theorem expand_add (s : SigmaN n) (a b : Repl K n) :
    expand s (a+b) = expand s a + expand s b := by simp [expand,add_mul,sum_add_distrib]

theorem expand_smul (s : SigmaN n) (c : K) (a : Repl K n) :
    expand s (c • a) = c • expand s a := by
  simp only [expand,Pi.smul_apply,map_smul,Submodule.coe_smul_of_tower,smul_mul_assoc,smul_sum]

theorem expansion (s : SigmaN n) (x : Poly K n) (hx : x ∈ T (base K s)) :
    ∃ h : Repl K n, x = expand s h := by
  induction hx using Submodule.span_induction with
  | zero => exact ⟨0,by simp [expand]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    exact ⟨a+b,(expand_add s a b).symm⟩
  | smul c _ _ ha =>
    obtain ⟨a,rfl⟩ := ha
    exact ⟨c • a,(expand_smul s c a).symm⟩
  | mem x hx =>
    obtain ⟨⟨g,⟨a,j⟩⟩,rfl⟩ := hx
    refine ⟨fun k h => if k = j ∧ h = g then rowSign K s a else 0,?_⟩
    dsimp only
    rw [factor_deriv,expand,sum_eq_single j]
    · simp [linear_apply,ite_smul]
    · intro k _ hk; simp [hk,linear_apply]
    · simp

def atGrid (x : Fin n → Fin n → K) : Poly K n →ₐ[K] K := aeval fun g => x g.2 g.1

def dot (u v : Fin n → K) := ∑ a, u a * v a

def replaceVal (h : Cell n → K) (x : Fin n → Fin n → K) :=
  ∑ k, dot (fun a => h (a,k)) (x k)

def holes (s : SigmaN n) (x : Fin n → Fin n → K) (j : Fin n) :=
  ∏ l ∈ univ.erase j, col s (x l)

theorem at_expand (s : SigmaN n) (h : Repl K n) (x : Fin n → Fin n → K) :
    atGrid x (expand s h) = ∑ j, replaceVal (h j) x * holes s x j := by
  simp only [atGrid,expand,linear_apply,map_sum,map_mul,map_smul,aeval_X,omitCol,map_prod,
    factor,smul_eq_mul,holes,col]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

def pairGrid (x : Fin n → Fin n → K) (j k : Fin n) (u v : Fin n → K) :=
  fun l => if l = j then u else if l = k then v else x l

theorem hole_pair (j k : Fin n) (jk : j ≠ k) (s : SigmaN n) (x : Fin n → Fin n → K)
    (u v : Fin n → K) :
    holes s (pairGrid x j k u v) j = col s v * tailProd j k s x := by
  unfold holes
  rw [← mul_prod_erase _ _ (show k ∈ univ.erase j by simp [jk.symm])]
  simp only [pairGrid,ite_eq_right jk.symm,↓reduceIte]
  congr 1
  exact prod_congr rfl fun l hl => by simp [(mem_erase.mp hl).1,(mem_erase.mp (mem_erase.mp hl).2).1]

theorem missing (j k : Fin n) (jk : j ≠ k) (s : SigmaN n) (h : Repl K n)
    (x : Fin n → Fin n → K) (v : Fin n → K) :
    atGrid (pairGrid x j k 0 v) (expand s h) =
      replaceVal (h j) (pairGrid x j k 0 v) * (col s v * tailProd j k s x) := by
  rw [at_expand,sum_eq_single j,hole_pair _ _ jk]
  · intro l _ hl
    have hz : holes s (pairGrid x j k 0 v) l = 0 :=
      prod_eq_zero (mem_erase.mpr ⟨hl.symm,mem_univ _⟩) (by simp [pairGrid,col])
    rw [hz,mul_zero]
  · simp

theorem off_test (j k : Fin n) (jk : j ≠ k) (s : SigmaN n) (h : Repl K n)
    (x : Fin n → Fin n → K) (v : Fin n → K) :
    atGrid (pairGrid x j k 0 v) (expand s h) + atGrid (pairGrid x j k 0 (-v)) (expand s h) =
    2 * (dot (fun a => h j (a,k)) v * col s v) * tailProd j k s x := by
  have hd : replaceVal (h j) (pairGrid x j k 0 v) -
      replaceVal (h j) (pairGrid x j k 0 (-v)) = 2 * dot (fun a => h j (a,k)) v := by
    unfold replaceVal
    rw [← sum_sub_distrib,sum_eq_single k]
    · simp [pairGrid,jk.symm,dot,two_mul,sub_eq_add_neg]
    · intro l _ hl; simp [pairGrid,hl]
    · simp
  rw [missing _ _ jk,missing _ _ jk,show col s (-v) = -col s v by simp [col]]
  linear_combination col s v * tailProd j k s x * hd

end PermExit1.F4_Chi.Kernel
