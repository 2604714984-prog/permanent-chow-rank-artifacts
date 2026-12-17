module

public import PermExit1.F3Pencil

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap

variable {K : Type*} [Field K] {n : ℕ} {E : Type*} [AddCommGroup E] [Module K E]

local infixl:70 " ⋆ₛ " => convolve
local infixl:70 " ∗ₛ " => sqMul

theorem convMono {U U' V V' : Ambient K n} (h : U ≤ U') (g : V ≤ V') :
    U ⋆ₛ V ≤ U' ⋆ₛ V' := Submodule.map₂_le_map₂ h g

theorem convSup (U V W : Ambient K n) :
    U ⋆ₛ (V ⊔ W) = (U ⋆ₛ V) ⊔ (U ⋆ₛ W) := Submodule.map₂_sup_right _ _ _ _

theorem convLeft (U V W : Ambient K n) :
    U ⋆ₛ (V ⋆ₛ W) = V ⋆ₛ (U ⋆ₛ W) := by rw [← convAssoc,convComm U,convAssoc]

theorem slotLeft (u v w : Sq K (Fin n)) : u ∗ₛ (v ∗ₛ w) = v ∗ₛ (u ∗ₛ w) := by
  rw [← sqMul_assoc,sqMul_comm u,sqMul_assoc]

def rowsSpace (R : Submodule K (E →ₗ[K] Sq K (Fin n))) (T : Submodule K E) : Ambient K n :=
  ⨆ B : R, T.map B.val

theorem rowsLe {R : Submodule K (E →ₗ[K] Sq K (Fin n))} {T : Submodule K E}
    {W : Ambient K n} :
    rowsSpace R T ≤ W ↔ ∀ B ∈ R, ∀ z ∈ T, B z ∈ W := by
  simp only [rowsSpace,iSup_le_iff,Submodule.map_le_iff_le_comap,Subtype.forall]
  rfl

def exchanges (R : Submodule K (E →ₗ[K] Sq K (Fin n))) (u : E →ₗ[K] Sq K (Fin n))
    (J : Ambient K n) := ∀ B ∈ R, ∀ x z, (u x ∗ₛ B z) - (u z ∗ₛ B x) ∈ J

variable {R : Submodule K (E →ₗ[K] Sq K (Fin n))} {u A : E →ₗ[K] Sq K (Fin n)}
    {J P : Ambient K n}

theorem exchangePair (ex : exchanges R u J) (ha : A ∈ R)
    (best : ∀ B ∈ R, ∀ x, A x ∈ P → ∃ t, B x - A t ∈ P) (T : Submodule K E) :
    let V := (P.comap A).map u
    (V ⋆ₛ V) ⋆ₛ rowsSpace R T ≤ range u ⋆ₛ (J ⊔ T.map u ⋆ₛ P) := by
  dsimp only
  rw [convAssoc]
  apply Submodule.map₂_le.mpr
  rintro _ ⟨y,hy,rfl⟩
  change _ ≤ (range u ⋆ₛ (J ⊔ T.map u ⋆ₛ P)).comap (sqMul (u y))
  apply Submodule.map₂_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  change rowsSpace R T ≤ ((range u ⋆ₛ (J ⊔ T.map u ⋆ₛ P)).comap (sqMul (u y))).comap (sqMul (u x))
  apply rowsLe.mpr
  intro B hb z hz
  rw [Submodule.mem_comap,Submodule.mem_comap]
  obtain ⟨t,ht⟩ := best B hb x hx
  have add {Z : Ambient K n} {x y : Sq K (Fin n)} (h : x-y ∈ Z) (g : y ∈ Z) : x ∈ Z :=
    (sub_add_cancel x y) ▸ Z.add_mem h g
  have uj {r q} (hq : q ∈ J) :
      u r ∗ₛ q ∈ range u ⋆ₛ (J ⊔ T.map u ⋆ₛ P) :=
    Submodule.apply_mem_map₂ _ (mem_range_self _ _) (Submodule.mem_sup_left hq)
  have up {r q} (hq : q ∈ P) :
      u r ∗ₛ (u z ∗ₛ q) ∈ range u ⋆ₛ (J ⊔ T.map u ⋆ₛ P) :=
    Submodule.apply_mem_map₂ _ (mem_range_self _ _)
      (Submodule.mem_sup_right (Submodule.apply_mem_map₂ _ ⟨z,hz,rfl⟩ hq))
  apply add (y := u y ∗ₛ (u z ∗ₛ B x))
  · rw [← map_sub];exact uj (ex B hb x z)
  apply add (y := u y ∗ₛ (u z ∗ₛ A t))
  · rw [← map_sub,← map_sub];exact up ht
  rw [slotLeft]
  apply add (y := u z ∗ₛ (u t ∗ₛ A y))
  · rw [← map_sub];exact uj (ex A ha y t)
  rw [slotLeft]
  exact up hy

theorem fifthCross {U V C X : Ambient K n}
    (vu : V ≤ U) (uu : U ⋆ₛ U ≤ J) (vc : (V ⋆ₛ V) ⋆ₛ C ≤ U ⋆ₛ J)
    (vx : (V ⋆ₛ V) ⋆ₛ X ≤ U ⋆ₛ (J ⊔ U ⋆ₛ (U ⊔ C))) :
    slotPower V 5 ⋆ₛ X ≤ slotPower J 3 := by
  have vv : V ⋆ₛ V ≤ J := (convMono vu vu).trans uu
  have vp : (V ⋆ₛ V) ⋆ₛ (U ⊔ C) ≤ U ⋆ₛ J := by
    rw [convSup,convComm _ U]
    exact sup_le (convMono le_rfl vv) vc
  have vd : (V ⋆ₛ V) ⋆ₛ (J ⊔ U ⋆ₛ (U ⊔ C)) ≤ J ⋆ₛ J := by
    rw [convSup,convLeft _ U]
    refine sup_le (convMono vv le_rfl) ((convMono le_rfl vp).trans ?_)
    rw [← convAssoc]
    exact convMono uu le_rfl
  have vx4 : (V ⋆ₛ V) ⋆ₛ ((V ⋆ₛ V) ⋆ₛ X) ≤ U ⋆ₛ (J ⋆ₛ J) := by
    refine (convMono le_rfl vx).trans ?_
    rw [convLeft]
    exact convMono le_rfl vd
  rw [show 5 = (2+2)+1 from rfl,slotSucc,slotAdd,slotSucc V 1,slotOne,
    convAssoc,convAssoc,slotSucc J,slotSucc J,slotOne]
  refine (convMono vu vx4).trans ?_
  rw [← convAssoc]
  exact convMono uu le_rfl

theorem rowCost [FiniteDimensional K E] (X : Ambient K n) (ax : range A ≤ X) (px : P ≤ X)
    (u : E →ₗ[K] Sq K (Fin n)) :
    finrank K (range u) + finrank K P ≤
      finrank K ((P.comap A).map u) + finrank K X := by
  let D := P.comap A
  have f := restrict_rank_add u D
  have fk := u.finrank_range_add_finrank_ker
  have f' := Submodule.finrank_mono (show D ⊓ ker u ≤ ker u from inf_le_right)
  have g := restrict_rank_add P.mkQ X
  have h := (P.mkQ.comp A).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at h
  rw [Submodule.ker_mkQ,inf_eq_right.mpr px] at g
  rw [rk,range_domRestrict] at g f
  rw [range_comp] at h
  have l := Submodule.finrank_mono (Submodule.map_mono (f := P.mkQ) ax)
  change finrank K (range A |>.map P.mkQ) + finrank K D = _ at h
  change _ ≤ finrank K (D.map u) + _
  omega

theorem crossSpace [FiniteDimensional K E] [Infinite K] (T : Submodule K E)
    (ex : exchanges R u J) (ur : u ∈ R)
    (uu : range u ⋆ₛ range u ≤ J) (tc : T.map u ⋆ₛ rowsSpace R T ≤ J) :
    ∃ V ≤ range u, finrank K (range u) + finrank K ↥(range u ⊔ rowsSpace R T) ≤
      finrank K V + finrank K (rowsSpace R ⊤) ∧ slotPower V 5 ⋆ₛ rowsSpace R ⊤ ≤ slotPower J 3 := by
  let P := range u ⊔ rowsSpace R T
  obtain ⟨A,hA,best⟩ := bestRow R P
  have sub (B) (h : B ∈ R) : range B ≤ rowsSpace R ⊤ := by
    rw [← Submodule.map_top]
    exact le_iSup (fun B : R ↦ Submodule.map B.val ⊤) ⟨B,h⟩
  have ps : P ≤ rowsSpace R ⊤ := sup_le (sub _ ur) (rowsLe.mpr fun B h z _ ↦ sub B h (mem_range_self ..))
  have vu : (P.comap A).map u ≤ range u := LinearMap.map_le_range
  refine ⟨_,vu,rowCost _ (sub _ hA) ps u,fifthCross (C := rowsSpace R T) vu uu ?_ ?_⟩
  · have v := exchangePair ex hA best T
    have l : T.map u ⋆ₛ P ≤ J := by
      unfold P
      rw [convSup]
      exact sup_le ((convMono LinearMap.map_le_range le_rfl).trans uu) tc
    exact v.trans (convMono le_rfl (sup_le le_rfl l))
  · have v := exchangePair ex hA best ⊤
    rw [Submodule.map_top] at v
    exact v

end PermExit1.F3
