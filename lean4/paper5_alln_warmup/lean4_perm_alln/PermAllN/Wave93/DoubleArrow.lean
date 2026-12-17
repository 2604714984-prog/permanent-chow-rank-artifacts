module
public import PermAllN.Wave93.Ledger

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I]

def block (L : I → Parent K n) (j : ℕ) :=
  ⨆ r : J K n 2, (M L (j+2)).map (jointStep L r.val (j+2))

def diff {V : Type*} [AddCommGroup V] [Module K V] (A B : Submodule K V) :=
  finrank K A - finrank K B

theorem dim_map {V Z : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Z] [Module K Z] {f : V →ₗ[K] Z} (hi : Function.Injective f)
    (U : Submodule K V) : finrank K (U.map f) = finrank K U := by
  have h : Function.Injective (f.domRestrict U) := fun _ _ e => Subtype.ext (hi e)
  rw [← range_domRestrict,finrank_range_of_inj h]

theorem double_arrow_between (L : I → Parent K n) (q : J K n 2) (j : ℕ)
    (hg : ∀ i, Good (slotMap (L i) q.val.val)) (hj : 2*(j+2)+2 ≤ n) (B : Submodule K (Ambient K I n (j+2+2)))
    (hb : (M L (j+2)).map (jointStep L q.val (j+2)) ≤ B) (sb : B ≤ M L (j+2+2)) :
    let f := jointStep L q.val j
    let g := jointStep L q.val (j+2)
    let E := LinearMap.range (g.comp f)
    let R := (W L (j+2)).map g
    let o₂ := diff (B ⊔ E) E
    let i₂ := diff (B ⊓ E) ((W L j).map (g.comp f))
    let t₂ := diff (B ⊓ R) ((M L (j+2)).map g)
    let z₂ := diff (M L (j+2+2)) (B ⊔ R)
    paid L (j+2) + paid L (j+2+2) + t₂ = o₂ + i₂ + z₂ := by
  intro f g E R o₂ i₂ t₂ z₂
  have inj (k : ℕ) (hk : 2*k+2 ≤ n) : Function.Injective (jointStep L q.val k) :=
    fun _ _ e => funext fun a =>
      (hg a).inj (slotMap_support (L a) q.val) k hk (congrFun e a)
  have hf : Function.Injective f := inj _ (by omega)
  have hgi : Function.Injective g := inj _ hj
  have h₁ := Submodule.finrank_mono (show E ≤ B ⊔ E from le_sup_right)
  have h₂ : (W L j).map (g.comp f) ≤ B ⊓ E := by
    refine le_inf ?_ (LinearMap.map_le_range)
    rintro _ ⟨x,hx,rfl⟩
    exact hb ⟨f x,sends L q j ⟨x,hx,rfl⟩,rfl⟩
  have h₃ : (M L (j+2)).map g ≤ B ⊓ R :=
    le_inf hb (Submodule.map_mono (root_le L _))
  have h₄ : B ⊔ R ≤ M L (j+2+2) :=
    sup_le sb (sends L q _)
  have a := Submodule.finrank_mono h₂
  have b := Submodule.finrank_mono h₃
  have c := Submodule.finrank_mono h₄
  have d := Submodule.finrank_mono (sends L q j)
  have e := Submodule.finrank_mono (sends L q (j+2))
  have u := Submodule.finrank_sup_add_finrank_inf_eq B E
  have v := Submodule.finrank_sup_add_finrank_inf_eq B R
  have hfg : Function.Injective (g.comp f) := fun _ _ eq => hf (hgi eq)
  have dr : finrank K R = width L (j+2) := dim_map hgi _
  have dm := dim_map hgi (M L (j+2))
  have dw := dim_map hfg (W L j)
  rw [dim_map hf] at d
  rw [dim_map hgi] at e
  unfold o₂ i₂ t₂ z₂ diff
  rw [paid,paid]
  unfold width rk W at *
  omega

theorem double_arrow (L : I → Parent K n) (q : J K n 2) (j : ℕ)
    (hg : ∀ i, Good (slotMap (L i) q.val.val)) (hj : 2*(j+2)+2 ≤ n) :
    let f := jointStep L q.val j
    let g := jointStep L q.val (j+2)
    let B := block L j
    let E := LinearMap.range (g.comp f)
    let R := (W L (j+2)).map g
    let o₂ := diff (B ⊔ E) E
    let i₂ := diff (B ⊓ E) ((W L j).map (g.comp f))
    let t₂ := diff (B ⊓ R) ((M L (j+2)).map g)
    let z₂ := diff (M L (j+2+2)) (B ⊔ R)
    paid L (j+2) + paid L (j+2+2) + t₂ = o₂ + i₂ + z₂ := by
  exact double_arrow_between L q j hg hj _ (le_iSup (fun r : J K n 2 =>
    (M L (j+2)).map (jointStep L r.val (j+2))) q)
    (iSup_le fun r => (Submodule.map_mono (root_le L _)).trans (sends L r _))

end PermAllN.Wave93
