module

public import PermExit1.MergeContact
public import PermExit1.MergeLow

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n}

/-- The guard on phi is only a proof argument. Extending to all degrees
this way keeps every valid subspace definitionally equal to the original. -/
def raw (P : Parent K n) (j : ℕ) : Op K n j →ₗ[K] Layer K (Fin n) j where
  toFun a S := slotMap P a.val S.val
  map_add' a b := by funext S; simp
  map_smul' c a := by funext S; simp

abbrev imageAt (P : Parent K n) (j : ℕ) := range (raw P j)

def pairing (K : Type u) [Field K] (n j : ℕ) :
    Layer K (Fin n) j →ₗ[K] Dual K (Layer K (Fin n) (n-j)) :=
  LinearMap.mk₂ K (fun u v ↦ ∑ S, u S * v ⟨S.valᶜ, by simp [card_compl,S.property]⟩)
    (by intros; simp [add_mul, sum_add_distrib])
    (by intros; simp [mul_assoc, mul_sum])
    (by intros; simp [mul_add, sum_add_distrib])
    (by intros; simp [mul_left_comm, mul_sum])

def outside (P : Parent K n) (j : ℕ) :=
  ker ((pairing K n j).compl₂ (imageAt P (n-j)).subtype)
def inside (P : Parent K n) (j : ℕ) := imageAt P j ⊓ outside P j
abbrev rad (P : Parent K n) (j : ℕ) := (inside P j).comap (imageAt P j).subtype
abbrev quotientAt (P : Parent K n) (j : ℕ) := ↥(imageAt P j) ⧸ rad P j

def multAt (P : Parent K n) (h : 2 ≤ n) (j : ℕ) :
    PermExit1P3C.Op K n 2 →ₗ[K] imageAt P j →ₗ[K] imageAt P (j+2) :=
  if hj : j+2 ≤ n then
    LinearMap.mk₂ K (fun Q u ↦ ⟨layerMul u.val (phi P 2 h (op K n 2 Q)),
      phi_mem_mul P j (by omega) hj _ _ u.property (mem_range_self _ _)⟩)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
      (by intros; apply Subtype.ext; simp)
  else 0

theorem widthPrice (P : Parent K n) (h : 2 ≤ n) (hj : j ≤ n) :
    let w := width P (by omega)
    let r := n/2
    Htrue P j hj ≤ finrank K (Phi P j hj) ∧
    finrank K (Phi P j hj) ≤ (if j = 0 then 1 else if w = 0 then 0 else (w+j-1).choose j) ∧
    (w ≤ r →
      2 * Htrue P r (by omega) ≤ n.choose r ∧
      Htrue P (n-r) (by omega) = Htrue P r (by omega) ∧
      (n = 2*r ∧ 2 ≤ r →
        2 * Htrue P (r-1) (by omega) ≤ n.choose (r-1) ∧
        Htrue P (r+1) (by omega) = Htrue P (r-1) (by omega))) := by
  intro w r
  obtain ⟨le,hi⟩ := widthBoundH P h j hj
  refine ⟨le,hi.trans ?_,fun hw => ?_⟩
  · change (w+j-1).choose j ≤ _
    split
    · subst j; exact (width_zero_degree w).le
    · split
      · rename_i e
        rw [e,width_zero _ (by omega)]
      · exact le_rfl
  obtain ⟨a,b⟩ := widthBoundH_central P h hw
  refine ⟨a,b,fun ⟨e,hr⟩ => ?_⟩
  obtain ⟨c,d,k⟩ := widthBoundH_shifted P h e hr hw
  refine ⟨?_,k⟩
  apply le_of_mul_le_mul_left _ (show 0 < r+1 by omega)
  rw [← mul_assoc,mul_comm (r+1)]
  exact (Nat.mul_le_mul_right _ d).trans c

variable [CharZero K]

theorem lowPrice (P : Parent K n) (hj : j ≤ n) (lo : 2*j ≤ n) (nz : ∀ t, P t ≠ 0)
    (v : ℕ) (hv : v ≤ Htrue P j hj) :
    v + 2 * finrank K (inner P j hj) ≤ n.choose j ∧
    PermExit1P3C.muHat ((v:ℝ)/n.choose j) ≤
      2 * PermExit1P3C.muHat (((v+finrank K (inner P j hj):ℕ):ℝ)/n.choose j) := by
  have height := Htrue_add_inner P j hj
  have a := outer_rank P j hj
  have b : finrank K (inner P j hj) ≤ finrank K (outer P j hj) :=
    Submodule.finrank_mono inf_le_right
  have c := lowImage P nz lo
  rw [Nat.cast_add]
  exact PermExit1P3.lowSide hj height (by omega) c hv

omit [CharZero K] in
theorem pairValue (P : Parent K n) (hj : j ≤ n) (f : PermExit1P3C.Op K n j) (g : PermExit1P3C.Op K n (n-j)) :
    qiPair P j hj (read P j hj (op K n j f)) (read P (n-j) (by omega) (op K n (n-j) g)) =
      PermExit1P3C.actPair K n j f (PermExit1P3C.homTransport (Nat.sub_sub_self hj)
        (PermExit1P3C.diff K n (n-j) n (Nat.sub_le n j) g (PermExit1P3C.term K n P))) := by
  rw [qiPair_read]
  change _ = (PermExit1P3C.act K n f.val.val (PermExit1P3C.act K n g.val.val (PermExit1P3C.term K n P).val)).coeff 0
  rw [term_eq,act_eq,act_eq,← act_mul,← act_mul,mul_comm (op K n _ g).val]
  rfl

def slots (L : ι → Parent K n) (h : 2 ≤ n) : PermExit1P3C.SlotHooks K n ι L h where
  Phi i j := ↥(imageAt (L i) j)
  instAddPhi _ _ := inferInstance
  instModPhi _ _ := inferInstance
  instFinPhi _ _ := inferInstance
  Qi i j := quotientAt (L i) j
  instAddQi _ _ := inferInstance
  instModQi _ _ := inferInstance
  instFinQi _ _ := inferInstance
  quotMap i j := (rad (L i) j).mkQ
  quotMap_surjective i j := (rad (L i) j).mkQ_surjective
  readMap i j hj := (read (L i) j hj).comp (op K n j).toLinearMap
  embQi i j hj := (range ((diff hj).flip (term (L i)))).subtype.comp
    (realize (L i) j hj).toLinearMap
  embQi_injective i j hj := Subtype.val_injective.comp (realize (L i) j hj).injective
  embQi_readMap i j hj f := by
    rw [term_eq,diff_eq]
    exact realize_read (L i) j hj _
  mulPhi i := multAt (L i) h
  innerDim i j := finrank K (inside (L i) j)
  outerDim i j := finrank K (outside (L i) j)
  innerDim_eq i j hj := (Nat.add_comm ..).trans (Htrue_add_inner (L i) j hj)
  outerDim_eq i j hj := (Nat.add_comm ..).trans (outer_rank (L i) j hj)
  pair_true i j hj := qiPair (L i) j hj
  pair_true_eval i _ hj := pairValue (L i) hj
  board_rank_eq j hj := by
    refine Eq.trans ?_ (board_basis K n j hj).2
    symm
    exact rank_transfer (op K n j).toLinearMap _ _ (op K n j).surjective
      (fun x => by change diff hj _ _ = 0 ↔ PermExit1P3C.diff K n j n hj _ _ = 0
                   rw [diff_eq,target_eq]; rfl)
  FullAt P := F4_0.FullAt P h
  FullAt_width i hi := by
    change finrank K (Phi (L i) 1 (by omega)) = _
    rw [F4_0.full_phi hi.1,finrank_top,layer_finrank,Nat.choose_one_right]
  FullAt_Htrue i j hj hi := F4_0.full_rank hi.1 j hj
  FullAt_doubleShadow a E i _ hi _ hj := fullShadow a E i hi hj
  widthBoundH i _ hj := widthPrice (L i) h hj
  contactDelete a D j hj := by
    obtain _|j := j
    · omega
    exact delete a D hj.2
  lowSide i _ hj := lowPrice (L i) hj

end Perm86.Merge
