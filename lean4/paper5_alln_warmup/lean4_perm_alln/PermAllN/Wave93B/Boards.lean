module
public import PermAllN.Wave93B.TensorBound
public import PermAllN.Wave93.TailCapacity
public import PermAllN.Wave93.Radical

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open Board MvPolynomial
variable {K I : Type*} [Field K] {j k : ℕ}

def OnLayer (B : Box n) (k : ℕ) := B.1.card = k ∧ B.2.card = k

def chart (K : Type*) [Field K] (n k : ℕ) : Poly K n →ₗ[K] (Box n → K) := by
  classical
  exact LinearMap.pi fun B => if h : OnLayer B k then
    test (opposite ⟨B,h.1.trans h.2.symm⟩) else 0

def coord (K : Type*) [Field K] (n j k : ℕ) := (chart K n k).comp (Board.polar K n j)

theorem chart_at {B : Box n} (h : OnLayer B k) (D : Op K n j) :
    coord K n j k D B = constantCoeff (act (monomial (graph ⟨B,h.1.trans h.2.symm⟩) 1)
      (act D.val (target K n).val)) := by
  have e (s : Board.Data n) : opposite (opposite s) = s := by ext <;> simp [opposite]
  simp only [coord,comp_apply,chart,pi_apply,dite_eq_left h,Board.test,e]
  rfl

theorem coord_layer {B : Box n} {D : Op K n j} (he : coord K n j k D B ≠ 0) : OnLayer B k := by
  by_contra hh
  simp [coord,chart,hh] at he

theorem coord_ker [CharZero K] (hj : j+k=n) : ker (coord K n j k) = J K n j := by
  apply le_antisymm
  · intro D hd
    change coord K n j k D = 0 at hd
    have e : (Board.coords K n j) ((Board.polar K n j).rangeRestrict D) = 0 := by
      funext s
      let B := opposite (forget s)
      have hb : OnLayer B.val k := by
        simp [B,opposite,forget,OnLayer,card_compl,s.1.property,s.2.property];omega
      have h := congrFun hd B.val
      simp only [coord,comp_apply,chart,pi_apply,dite_eq_left hb] at h
      have e : opposite ⟨B.val,hb.1.trans hb.2.symm⟩ = forget s := by ext <;> simp [opposite,B]
      rw [e] at h
      exact h
    exact congrArg Subtype.val ((map_eq_zero_iff _ (Board.coords K n j).injective).mp e)
  exact ker_le_ker_comp _ _

def vanishAt (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  ker ((project (K := K) P).comp (joint L j))

theorem vanish_iff {L : I → Parent K n} {P : Finset I} {D : Op K n j} :
    D ∈ vanishAt L P j ↔ ∀ i ∈ P, joint L j D i = 0 := by
  exact ⟨fun h i hi => congrFun (show project (K := K) P (joint L j D) = 0 from h) ⟨i,hi⟩,
    fun h => show project (K := K) P (joint L j D) = 0 from funext fun i => h i i.property⟩

def chartSpace (L : I → Parent K n) (P : Finset I) (j k : ℕ) :=
  (vanishAt L P j).map (coord K n j k)

theorem count_image {a b r c m d e f l : ℕ}
    (h : a+r=c+b) (h₁ : b+l=d) (h₂ : m+l=e) (h₃ : a+e=f) (h₄ : c+d=f) : m=r := by omega

theorem chart_dim [Fintype I] [CharZero K] {w : I → K} {L : I → Parent K n}
    (h : TrueTable w L) (P : Finset I) (hj : j+k=n) :
    finrank K (chartSpace L P j k) = residual L P j := by
  let f : Op K n j →ₗ[K] Ambient K P n j := (project (K := K) P).comp (joint L j)
  have ha : a L P j = rk f := by rw [a,← range_comp]
  have hb : b L P j = rk (K := K) (V := Ambient K P n j) (X := ↥(J K n j)) (f.domRestrict (J K n j)) := by
    rw [b,← range_comp];rfl
  have eq := (prefix_equations h P j).2.1
  rw [ha,hb,← polar_rank K] at eq
  have e₁ := restrict_rank f (J K n j)
  have e₂ := restrict_rank (coord K n j k) (ker f)
  rw [coord_ker hj,inf_comm] at e₂
  have e₃ : rk f + finrank K (ker f) = finrank K (Op K n j) := f.finrank_range_add_finrank_ker
  have e₄ : rk (polar K n j) + finrank K (J K n j) = finrank K (Op K n j) :=
    (polar K n j).finrank_range_add_finrank_ker
  rw [chartSpace,← range_domRestrict]
  exact count_image eq e₁ e₂ e₃ e₄

end PermAllN.Wave93B

