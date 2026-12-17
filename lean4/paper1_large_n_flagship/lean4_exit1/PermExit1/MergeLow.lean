module

public import PermExit1.F3
public import PermExit1P3.Roots

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open F3 MvPolynomial

def scaleSq (w : Fin n → K) : Sq K (Fin n) →ₗ[K] Sq K (Fin n) where
  toFun x S := (∏ i ∈ S, w i) * x S
  map_add' _ _ := by funext; simp [mul_add]
  map_smul' _ _ := by funext; simp [mul_left_comm]

theorem scaleSq_inj {w : Fin n → K} (h : ∀ t, w t ≠ 0) :
    Function.Injective (scaleSq w) := by
  intro x y e
  funext S
  exact mul_left_cancel₀ (show (∏ i ∈ S,w i) ≠ 0 from prod_ne_zero_iff.mpr fun i _ => h i)
    (congrFun e S)

theorem scaleSq_mul (w : Fin n → K) (x y : Sq K (Fin n)) :
    scaleSq w (sqMul x y) = sqMul (scaleSq w x) (scaleSq w y) := by
  funext S
  change (∏ i ∈ S, w i) * sqMul x y S = _
  rw [sqMul_apply, mul_sum, sqMul_apply]
  apply sum_congr rfl
  intro T h
  change _ = ((∏ i ∈ T, w i) * x T) * ((∏ i ∈ S \ T, w i) * y (S \ T))
  rw [← prod_sdiff (mem_powerset.mp h) (f := w)]
  ring

variable [CharZero K] (P : Parent K n)

theorem regularLetter (nz : ∀ t, P t ≠ 0) :
    ∃ f : Op K n 1, ∃ w : Fin n → K, (∀ t, w t ≠ 0) ∧
      slotMap P f.val = scaleSq w (allOnes K n) := by
  let l (t : Fin n) : Op K n 1 →ₗ[K] K :=
    (LinearMap.proj {t}).comp ((slotMap P).domRestrict (opSpace K n 1))
  let _ : Infinite K := Infinite.of_injective (fun m : ℕ => (m : K)) Nat.cast_injective
  obtain ⟨f,hf⟩ := avoidSpaces (fun t => ker (l t)) univ
  refine ⟨f,fun t => l t f,fun t => hf t (mem_univ _) ?_,?_⟩
  · intro he
    apply nz t
    funext g
    have z : cellOp K g ∈ ker (l t) := by rw [he]; trivial
    exact (slotMap_X P g t).symm.trans (mem_ker.mp z)
  · funext S
    by_cases h : S.card = 1
    · obtain ⟨t,rfl⟩ := card_eq_one.mp h
      change _ = (∏ i ∈ ({t} : Finset (Fin n)),l i f) * allOnes K n {t}
      rw [prod_singleton,allOnes,ite_eq_left (card_singleton t),mul_one]; rfl
    · rw [slotMap_support P f _ h]
      change _ = _ * allOnes K n S
      rw [allOnes,ite_eq_right h,mul_zero]

omit [CharZero K] in
theorem letterPower (f : Op K n 1) (w : Fin n → K)
    (hf : slotMap P f.val = scaleSq w (allOnes K n)) (d : ℕ) :
    ∃ g : Op K n d, slotMap P g.val = scaleSq w (onesPow K n d) := by
  induction d with
  | zero =>
    refine ⟨⟨1,isHomogeneous_one _ _⟩,?_⟩
    change slotMap P 1 = _
    rw [slotMap_one,onesPow]
    funext S
    change unit K ∅ S = (∏ i ∈ S,w i) * unit K ∅ S
    by_cases h : S = ∅ <;> simp [unit,h]
  | succ d ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨mulOp g f,?_⟩
    rw [mulOp_val,slotMap_mul,hg,hf,onesPow,scaleSq_mul,sqMul_comm]

theorem times_inj (lo : 2*j ≤ n) (w : Fin n → K) (hw : ∀ i, w i ≠ 0) :
    Function.Injective ((sqMul.flip (scaleSq w (onesPow K n (n-2*j)))).comp
      (embedLayer (K:=K) (I:=Fin n) (j:=j))) := by
  have repr (u : Layer K (Fin n) j) :
      ∃ v : Layer K (Fin n) j, embedLayer u = scaleSq w (embedLayer v) := by
    refine ⟨fun S => u S / (∏ t ∈ S.val,w t),?_⟩
    funext S
    change _ = (∏ i ∈ S, w i) * embedLayer _ S
    by_cases h : S.card = j
    · rw [embedLayer_apply,embedLayer_apply,dite_eq_left h,dite_eq_left h]
      exact (mul_div_cancel₀ _ (prod_ne_zero_iff.mpr fun i _ => hw i)).symm
    · rw [embedLayer_ne _ _ h,embedLayer_ne _ _ h,mul_zero]
  intro x y e
  obtain ⟨u,hu⟩ := repr x
  obtain ⟨v,hv⟩ := repr y
  change sqMul (embedLayer x) _ = sqMul (embedLayer y) _ at e
  rw [hu,hv,← scaleSq_mul,← scaleSq_mul] at e
  have uv : u = v := (complementInjective K lo).2.1
    (congrArg (Bridge.select K (Subtype.val : Sub (Fin n) (n-j) → _)) (scaleSq_inj hw e))
  exact embedLayer_injective (hu.trans (uv ▸ hv.symm))

theorem lowImage (nz : ∀ t, P t ≠ 0) (lo : 2*j ≤ n) :
    finrank K (Phi P j (by omega)) ≤ finrank K (Phi P (n-j) (by omega)) := by
  obtain ⟨f,w,hw,hf⟩ := regularLetter P nz
  obtain ⟨g,hg⟩ := letterPower P f w hf (n-2*j)
  have h : j+(n-2*j) ≤ n := by omega
  let M := (layerMul (j:=j)).flip (phi P (n-2*j) (by omega) g)
  have mi : Function.Injective M := by
    intro x y e
    have E := congrArg embedLayer e
    change embedLayer (layerMul x _) = embedLayer (layerMul y _) at E
    rw [embedLayer_layerMul,embedLayer_layerMul,embed_phi,hg] at E
    exact times_inj lo w hw E
  have he : finrank K (Phi P j (by omega)) ≤ finrank K (Phi P (j+(n-2*j)) h) := by
    rw [(Phi P j (by omega)).equivMapOfInjective M mi |>.finrank_eq]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr fun x hx =>
      phi_mem_mul P j (by omega) h x _ hx (mem_range_self _ _))
  have eq (d k : ℕ) (hd : d ≤ n) (hk : k ≤ n) (e : d = k) :
      finrank K (Phi P d hd) = finrank K (Phi P k hk) := by subst k; rfl
  exact he.trans_eq (eq _ _ _ _ (by omega))

end Perm86.Merge
