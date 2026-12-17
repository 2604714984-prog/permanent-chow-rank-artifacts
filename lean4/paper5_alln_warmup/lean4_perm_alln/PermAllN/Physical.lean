module
public import PermAllN.Open
public import PermAllN.Target
public import PermAllN.Slots

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Block
variable {K : Type*} [Field K] {n : ℕ}

abbrev Coeff (K : Type*) (n : ℕ) := Cell n → Cell n → K

/-- On genuine rectangles coefficients change sign on exchanging columns.
Incident pairs, including diagonals, are free. -/
def Valid (A : Coeff K n) : Prop :=
  ∀ e f, e.1 ≠ f.1 → e.2 ≠ f.2 → A (e.1,f.2) (f.1,e.2) = -A e f

def phys (A : Coeff K n) : Op K n 2 := ∑ e, ∑ f, A e f • cellPair K e f

theorem Valid.ann [CharZero K] {A : Coeff K n} (h : Valid A) :
    act (phys A).val (target K n).val = 0 := by
  let B := fun e f => A e f • act (cellPair K e f).val (target K n).val
  have he (e f : Cell n) : B (e.1,f.2) (f.1,e.2) = -B e f := by
    by_cases ha : e.1 = f.1 ∨ e.2 = f.2
    · have hb : (e.1,f.2).1 = (f.1,e.2).1 ∨ (e.1,f.2).2 = (f.1,e.2).2 :=
        ha.imp_right Eq.symm
      simp [B,axis_ann _ _ ha,axis_ann _ _ hb]
    push Not at ha
    have hh := rectangle_ann (K := K) e.1 f.1 e.2 f.2
    rw [Submodule.coe_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at hh
    simp only [B,h e f ha.1 ha.2,neg_smul,← hh]
  let τ : Function.Involutive (fun p : Cell n × Cell n =>
      ((p.1.1,p.2.2),(p.2.1,p.1.2))) := fun _ => rfl
  have hs := Equiv.sum_comp τ.toPerm (fun p => B p.1 p.2)
  change (∑ p : Cell n × Cell n, B (p.1.1,p.2.2) (p.2.1,p.1.2)) =
    (∑ p : Cell n × Cell n, B p.1 p.2) at hs
  simp only [Fintype.sum_prod_type, he, sum_neg_distrib] at hs
  simp only [phys, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_prod_type]
  exact neg_eq_self.mp hs

def kernel (L : Parent K n) (A : Coeff K n) (i j : Fin n) :=
  ∑ e, ∑ f, A e f * (L i e * L j f)

def assemble (B : Fin n → Fin n → K) : Sq K (Fin n) :=
  ∑ i, ∑ j, B i j • sqMul (unit K {i}) (unit K {j})

theorem line (L : Parent K n) (e : Cell n) :
    slotMap L (MvPolynomial.X e) = ∑ i, L i e • unit K {i} := by
  funext S
  by_cases h : S.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    simp [slotMap_X,unit,mul_ite]
  · rw [slotMap_support L (⟨_, MvPolynomial.isHomogeneous_X K e⟩ : Op K n 1) S h]
    symm
    rw [Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    have he : S ≠ {i} := by intro he; simp [he] at h
    simp [unit,he]

theorem read_eq (L : Parent K n) (A : Coeff K n) :
    slotMap L (phys A).val = assemble (kernel L A) := by
  have hp (e f : Cell n) :
      slotMap L (cellPair K e f).val =
        ∑ i, ∑ j, (L i e * L j f) • sqMul (unit K {i}) (unit K {j}) := by
    change slotMap L (MvPolynomial.X e * MvPolynomial.X f) = _
    simp only [slotMap_mul,line,map_sum,LinearMap.sum_apply,map_smul,
      LinearMap.smul_apply,smul_sum,mul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => smul_comm _ _ _
  simp only [phys,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,hp,
    smul_sum, smul_smul, assemble, kernel, sum_smul]
  let b := fun (p : Cell n × Cell n) (z : Fin n × Fin n) =>
    (A p.1 p.2 * (L z.1 p.1 * L z.2 p.2)) • sqMul (unit K {z.1}) (unit K {z.2})
  simpa only [Fintype.sum_prod_type, b] using
    (sum_comm (s := univ) (t := univ) (f := b))

end PermAllN
