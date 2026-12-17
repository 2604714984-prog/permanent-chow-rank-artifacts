module

public import PermExit1.F3Defect
public import PermExit1.F3Contract

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Matrix Finset Module LinearMap Bridge

variable {K : Type*} [Field K] {m s q : ℕ}

theorem siteSum (T : Sub (Fin m) (s+1)) (v : Layer K (Fin m) 1) (u : Layer K (Fin m) s) :
    (∑ S : Sub (Fin m) s, ∑ i ∈ S.valᶜ,
      if T.val = insert i S.val then v (singleton i) * u S else 0) = layerMul u v T := by
  have h (S : Sub (Fin m) s) :
      (∑ i ∈ S.valᶜ, if T.val = insert i S.val then v (singleton i) * u S else 0) =
      ∑ i ∈ T.val, if i ∉ S.val ∧ T.val = insert i S.val then v (singleton i) * u S else 0 := by
    rw [← sum_filter_of_ne (p := fun i ↦ i ∈ T.val) (by
      intro i _ hi
      by_contra hn
      apply hi
      apply ite_eq_right
      intro e
      exact hn (e.symm ▸ mem_insert_self _ _))]
    rw [← show T.val.filter (fun i ↦ i ∉ S.val) = S.valᶜ.filter (fun i ↦ i ∈ T.val) by
      ext;simp [and_comm],sum_filter]
    simp [ite_and]
  simp_rw [h]
  rw [sum_comm,← embedLayer_sub (layerMul u v),embedLayer_layerMul,sqMul_comm,
    sqMul_singleton _ _ (embedLayer_ne v)]
  apply sum_congr rfl
  intro i hi
  let S : Sub (Fin m) s := ⟨T.val.erase i,by rw [card_erase_of_mem hi,T.property];omega⟩
  rw [Fintype.sum_eq_single S]
  · rw [ite_eq_left ⟨notMem_erase _ _,(insert_erase hi).symm⟩]
    exact congrArg₂ (· * ·) (embedLayer_sub v (singleton i)).symm (embedLayer_sub u S).symm
  · intro R hn
    apply ite_eq_right
    rintro ⟨hr,he⟩
    exact hn (Subtype.ext (show R.val = T.val.erase i by rw [he,erase_insert hr]))

def flatten (Y : Space K m s) (q : ℕ) :
    (Aux q (s+1) → Y) →ₗ[K] (Col m s q → K) :=
  LinearMap.pi fun a ↦ (((LinearMap.proj a.1).domRestrict Y).comp (LinearMap.proj a.2))

theorem onAux (l : Matrix (Fin m) (Fin q) K) (v : Fin q → Layer K (Fin m) 1)
    (hv : ∀ a i, l i a = v a (singleton i)) (Y : Space K m s) (x : Aux q (s+1) → Y)
    (T : Sub (Fin m) (s+1)) (β : Aux q s) :
    (Adj s l *ᵥ flatten Y q x) (T,β) =
      (∑ a, (((Sym.cons a β).val.count a : K)) •
        layerMul (x (Sym.cons a β)).val (v a)) T := by
  rw [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply]
  have h (S : Sub (Fin m) s) :
      (∑ α : Aux q (s+1), Adj s l (T,β) (S,α) * flatten Y q x (S,α)) =
      ∑ a, ((Sym.cons a β).val.count a : K) *
        (∑ i ∈ S.valᶜ, if T.val = insert i S.val then
          v a (singleton i) * (x (Sym.cons a β)).val S else 0) := by
    simp only [Adj,of_apply,sum_mul,mul_sum]
    rw [sum_comm,sum_comm (s := univ) (t := S.valᶜ)]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [Fintype.sum_eq_single (Sym.cons a β)]
    · by_cases ht : T.val = insert i S.val
      · rw [ite_eq_left ⟨ht,rfl⟩,ite_eq_left ht,hv,mul_assoc]
        rfl
      · rw [ite_eq_right (fun he ↦ ht he.1),ite_eq_right ht,zero_mul,mul_zero]
    · intro α hn
      rw [ite_eq_right (fun he ↦ hn (Subtype.ext he.2)),zero_mul]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← mul_sum,siteSum]
  rfl


def unpack (Z : Space K m (s+1)) (q : ℕ) :
    (Aux q s → Z) →ₗ[K] (Row m s q → K) :=
  LinearMap.pi fun a ↦ (((LinearMap.proj a.1).domRestrict Z).comp (LinearMap.proj a.2))

theorem actionBound (l : Matrix (Fin m) (Fin q) K) (V : Space K m 1) (Y : Space K m s)
    (hl : ∀ a, ∃ v ∈ V, ∀ i, l i a = v (singleton i)) :
    Fintype.card (Aux q (s+1)) * finrank K Y ≤
    Fintype.card (Aux q s) * finrank K (product Y V) + finrank K (ker (Adj s l).mulVecLin) := by
  choose v hv he using hl
  let P := product Y V
  let g := (Adj s l).mulVecLin.comp (flatten Y q)
  have hr : range g ≤ range (unpack P q) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨fun β ↦ ⟨∑ a, (((Sym.cons a β).val.count a : K)) •
      layerMul (x (Sym.cons a β)).val (v a),?_⟩,?_⟩
    · exact P.sum_mem fun a _ ↦ P.smul_mem _
        (Submodule.apply_mem_map₂ _ (x _).property (hv a))
    · exact funext fun t ↦ (onAux l v he Y x t.1 t.2).symm
  have hin : Function.Injective (flatten Y q) := by
    intro x y h
    exact funext fun α ↦ Subtype.ext (funext fun S ↦ congrFun h (S,α))
  have hk : (ker g).map (flatten Y q) ≤ ker (Adj s l).mulVecLin := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx
  have h₁ := (Submodule.finrank_mono hr).trans (finrank_range_le (unpack P q))
  have h₂ := Submodule.finrank_mono hk
  rw [← ((ker g).equivMapOfInjective _ hin).finrank_eq] at h₂
  have h := (g.finrank_range_add_finrank_ker).symm.le.trans (Nat.add_le_add h₁ h₂)
  rw [finrank_pi_fintype,finrank_pi_fintype,sum_const,sum_const,card_univ,card_univ,
    smul_eq_mul,smul_eq_mul] at h
  exact h


def den (Y : Space K m s) : ℚ := (finrank K Y : ℚ) / m.choose s

def cost (V : Space K m 1) (q : ℕ) : ℚ :=
  (∑ A : Sub (Fin m) q, ((q:ℚ) - finrank K (projected V A.val))) / (q * (m.choose q:ℚ))

theorem normalizeSize (x y z a b c d e u : ℕ)
    (hc : 0 < c) (hd : 0 < d) (he : 0 < e) (hu : 0 < u)
    (h₁ : d*a = u*c) (h₂ : e*b = u*c) (h : a*x ≤ b*y + c*z) :
    (x:ℚ)/d ≤ (y:ℚ)/e + (z:ℚ)/u := by
  have ht := congrArg (Nat.cast : ℕ → ℚ) h₁
  have hr := congrArg (Nat.cast : ℕ → ℚ) h₂
  push_cast at ht hr
  apply (mul_le_mul_iff_of_pos_left (show (0:ℚ) < u*c by positivity)).mp
  rw [mul_add,show (u:ℚ)*c*((x:ℚ)/d) = a*x by rw [← ht];field_simp,
    show (u:ℚ)*c*((y:ℚ)/e) = b*y by rw [← hr];field_simp,
    show (u:ℚ)*c*((z:ℚ)/u) = c*z by field_simp]
  exact_mod_cast h

theorem lowerNeighbor [CharZero K] (hq : 0 < q ∧ q ≤ m) (hm : m = 2*s+q)
    (V : Space K m 1) (Y : Space K m s) :
    den Y ≤ den (product Y V) + cost V q := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  obtain ⟨l,hl,hr⟩ := simultaneous q V
  have h := (actionBound l V Y hl).trans (Nat.add_le_add_left (adj_defect hq hm l) _)
  have he (A : Sub (Fin m) q) : q - (rows l A.val).rank = defect V A.val := by
    rw [hr,defect,A.property];rfl
  simp_rw [he] at h
  have hc : 0 < catalan s := by
    by_contra! hn
    have hh := succ_mul_catalan_eq_centralBinom s
    rw [show catalan s = 0 by omega,mul_zero,Nat.centralBinom] at hh
    exact (Nat.choose_pos (by omega : s ≤ 2*s)).ne' hh.symm
  obtain ⟨h₁,h₂⟩ := adjSize m s q hq hm
  simp only [Fintype.card_prod,Sub,Fintype.card_finset_len,Fintype.card_fin] at h₁ h₂
  have hh := normalizeSize _ _ _ _ _ _ _ _ _ hc
    (Nat.choose_pos (by omega : s ≤ m)) (Nat.choose_pos (by omega : s+1 ≤ m))
    (Nat.mul_pos hq.1 (Nat.choose_pos hq.2)) h₂ (h₁.trans h₂) h
  have hu (A : Sub (Fin m) q) : (defect V A.val : ℚ) =
      (q:ℚ) - finrank K (projected V A.val) := by
    rw [defect,Nat.cast_sub (project_le _ _),A.property]
  rw [Nat.cast_sum,Nat.cast_mul] at hh
  simp_rw [hu] at hh
  exact hh


theorem topComplement {d : ℕ} (hs : s + d = m) (Y : Space K m s) :
    ∃ Z : Space K m d, den Z + den Y = 1 ∧
      ∀ z, z ∈ Z ↔ ∀ y ∈ Y, sqMul (embedLayer z) (embedLayer y) univ = 0 := by
  have hd : d ≤ m := by omega
  have he : s = m-d := by omega
  subst s
  obtain ⟨e,he⟩ := top_equiv K hd
  refine ⟨Y.dualAnnihilator.comap e.toLinearMap,?_,?_⟩
  · have h := Subspace.finrank_add_finrank_dualAnnihilator_eq Y
    rw [layer_finrank,Nat.choose_symm hd] at h
    rw [den,den,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,Nat.choose_symm hd,
      ← add_div,add_comm,← Nat.cast_add,h,div_self]
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne'
  · intro z
    rw [Submodule.mem_comap,he,Submodule.mem_dualAnnihilator]
    simp only [top_eq_mul]

theorem neighbor [CharZero K] (hq : 0 < q ∧ q ≤ m) (_hs : s < m)
    (side : m = 2*s+q ∨ 2*s+2 = m+q) (V : Space K m 1) (Y : Space K m s) :
    den Y ≤ den (product Y V) + cost V q := by
  rcases side with h | h
  · exact lowerNeighbor hq h V Y
  let d := m-(s+1)
  obtain ⟨Z,hz,hZ⟩ := topComplement (by unfold d;omega : s+1+d = m) (product Y V)
  obtain ⟨W,hw,hW⟩ := topComplement (by unfold d;omega : s+(d+1) = m) Y
  have ht : product Z V ≤ W := by
    apply Submodule.map₂_le.mpr
    intro z h1 v h2
    apply (hW _).mpr
    intro y h3
    have he := (hZ z).mp h1 (layerMul y v) (Submodule.apply_mem_map₂ _ h3 h2)
    rw [embedLayer_layerMul,sqMul_comm (embedLayer y)] at he
    rw [embedLayer_layerMul,sqMul_assoc]
    exact he
  have hle : den (product Z V) ≤ den W := by
    unfold den
    exact div_le_div_of_nonneg_right (by exact_mod_cast Submodule.finrank_mono ht) (by positivity)
  have hl := lowerNeighbor hq (by unfold d;omega : m = 2*d+q) V Z
  linarith

end PermExit1.F3
