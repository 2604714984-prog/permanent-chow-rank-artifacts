module

public import PermExit1.F4All

set_option maxHeartbeats 260000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem pair_zero [CharZero K] (P : Parent K n) (hn : 2 ≤ n) (li : LinearIndependent K P)
    (Q : Op K n 2) :
    act Q.val (term P).val = 0 ↔ ∀ b c, b ≠ c → slotMap P Q.val {b,c} = 0 := by
  rw [← mem_Ann _ hn,← read_ker,mem_ker,read,comp_apply,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero,inRad,Submodule.mem_comap,no_rad li,Submodule.mem_bot]
  change phi P 2 hn Q = 0 ↔ _
  constructor
  · intro h b c bc
    rw [← embed_phi P 2 hn,h,map_zero]
    rfl
  · intro h
    funext S
    obtain ⟨b,c,hbc,he⟩ := card_eq_two.mp S.property
    change slotMap P Q.val S.val = 0
    rw [he,h _ _ hbc]

theorem cell_read (P : Parent K n) (g h : Cell n) {b c : Fin n} (bc : b ≠ c) :
    slotMap P (cellPair K g h).val {b,c} = P b g * P c h + P c g * P b h := by
  change slotMap P (X g * X h) _ = _
  rw [slotMap_mul,sqMul_singleton _ _ (show ∀ S, S.card ≠ 1 → slotMap P (X g) S = 0 from slotMap_support P (cellOp K g))]
  simp [bc,erase_insert_of_ne bc,slotMap_X]

def dir (K : Type u) [Field K] (o : Bool) (a : Fin n) (x : Fin n → K) : Op K n 1 :=
  ∑ i, x i • cellOp K (pos o a i)

def row (P : Parent K n) (o : Bool) (a : Fin n) : (Fin n → K) →ₗ[K] (Fin n → K) where
  toFun x t := ∑ i, x i * P t (pos o a i)
  map_add' x y := by funext t; simp [add_mul,sum_add_distrib]
  map_smul' r x := by funext t; simp [mul_sum,mul_assoc]

theorem row_apply (P : Parent K n) (o : Bool) (a : Fin n) (x : Fin n → K) (b) :
    row P o a x b = ∑ i, x i * P b (pos o a i) := rfl

theorem row_single (P : Parent K n) (o : Bool) (a i b : Fin n) :
    row P o a (Pi.single i 1) b = P b (pos o a i) := by
  simp [row_apply,Pi.single_apply]

def quad (o : Bool) (a : Fin n) (x y : Fin n → K) := mulOp (dir K o a x) (dir K o a y)

theorem quad_read (P : Parent K n) (o : Bool) (a : Fin n) (x y : Fin n → K)
    {b c : Fin n} (bc : b ≠ c) :
    slotMap P (quad o a x y).val {b,c} =
      row P o a x b * row P o a y c + row P o a x c * row P o a y b := by
  have he (x : Fin n → K) (i) : slotMap P (dir K o a x).val {i} = row P o a x i := by
    simp [dir,cellOp,slotMap_X,row_apply]
  rw [quad,mulOp_val,slotMap_mul,sqMul_singleton _ _ (slotMap_support P (dir K o a x))]
  simp [bc,erase_insert_of_ne bc,he]

theorem quad_mem [CharZero K] (hn : 2 ≤ n) (o : Bool) (a : Fin n) (x y : Fin n → K) :
    quad o a x y ∈ J_phys K n hn := by
  unfold quad dir
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  rw [J_phys,IP,mem_Ann]
  exact axis_ann (K := K) (pos o a j) (pos o a i) (by cases o <;> simp [pos])

theorem span_detect [CharZero K] (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (sp : Span L n3 D) (q : Op K n 1) (hq : ∀ i ∈ D, ∀ t, slotMap (L i) q.val {t} = 0) :
    q = 0 := by
  have h (i) (hi : i ∈ D) : phi (L i) 1 (by omega) q = 0 := by
    funext S
    obtain ⟨b,hb⟩ := card_eq_one.mp S.property
    change slotMap (L i) q.val S.val = 0
    rw [hb,hq i hi]
  have hm : q ∈ IF L D 1 (by omega) := by
    rw [IF]
    simp only [Submodule.mem_iInf,← read_ker,mem_ker]
    intro i hi
    unfold read
    rw [comp_apply,show (phi (L i) 1 (by omega)).rangeRestrict q = 0 from
      Subtype.ext (h i hi),map_zero]
  have he := (polarIdentification L D 1 (by omega)).1
  rw [show (⨆ i ∈ D, range (polarMap (term (L i)) 1 (by omega))) = ⊤ from sp,
    Submodule.map_top,LinearEquiv.range] at he
  have hi : IF L D 1 (by omega) = ⊥ := by
    apply Subspace.dualAnnihilator_inj.mp
    rw [← he,Submodule.dualAnnihilator_bot]
  rw [hi] at hm
  exact hm

theorem span_entry [CharZero K] (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (sp : Span L n3 D) (g : Cell n) : ∃ i ∈ D, ∃ b, L i b g ≠ 0 := by
  by_contra! h
  have he := span_detect L n3 D sp (cellOp K g) (fun i hi t => (slotMap_X (L i) g t).trans (h i hi t))
  exact X_ne_zero g (congrArg Subtype.val he)

end PermExit1.F4_0
