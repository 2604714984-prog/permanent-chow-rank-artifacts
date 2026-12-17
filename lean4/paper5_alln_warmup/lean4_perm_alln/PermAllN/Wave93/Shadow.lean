module
public import PermAllN.Wave93.Leading
public import Mathlib.Combinatorics.Enumerative.DoubleCounting

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def levels (n j : ℕ) := (univ : Face n).powersetCard j
theorem levels_card (n j : ℕ) : (levels n j).card = n.choose j := by
  simp [levels]

def leaders {j : ℕ} (U : Submodule K (Layer K (Fin n) j)) :=
  piv (U.map embedLayer)

theorem leaders_card {j : ℕ} (U : Submodule K (Layer K (Fin n) j)) :
    (leaders U).card = finrank K U := by
  rw [leaders,piv_card,dim_map embedLayer_injective]

theorem leader_size {j : ℕ} {U : Submodule K (Layer K (Fin n) j)} {S}
    (h : S ∈ leaders U) : S.card = j := by
  obtain ⟨_,⟨x,_,rfl⟩,hx⟩ := (mem_piv _ _).mp h
  exact by_contra fun e => hx.1 (embedLayer_ne x S e)

def Covers (F H O : Finset (Face n)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ H, Disjoint S T → S ∪ T ∈ O

theorem physical_cover (L : I → Parent K n) (s : Finset I) (i : I) (j : ℕ) :
    Covers (leaders (slice (W L j) s i)) (leaders (Y (L i)))
      (leaders (slice (M L (j+2)) s i)) := by
  intro S hS T hT hd
  obtain ⟨_,⟨x,hx,rfl⟩,ha⟩ := (mem_piv _ _).mp hS
  obtain ⟨_,⟨z,hz,rfl⟩,hb⟩ := (mem_piv _ _).mp hT
  exact (mem_piv _ _).mpr ⟨_,⟨_,lift_slice L s i j hx hz,embedLayer_layerMul x z⟩,
    lead_product ha hb hd⟩

theorem count_shadow {F H O : Finset (Face n)} {j h : ℕ}
    (hf : ∀ S ∈ F, S.card = j) (hh : ∀ T ∈ H, T.card = 2)
    (ho : ∀ Z ∈ O, Z.card = j+2) (hc : Covers F H O) (hd : n.choose 2 ≤ H.card + h) :
    F.card * ((n-j).choose 2 - h) ≤ O.card * (j+2).choose j := by
  apply Finset.card_mul_le_card_mul (fun S Z => S ⊆ Z)
  · intro S hs
    let A := Sᶜ.powersetCard 2
    have hu : A ∪ H ⊆ levels n 2 := by
      intro T ht
      refine mem_powersetCard.mpr ⟨subset_univ _,?_⟩
      rcases mem_union.mp ht with ha|hb
      · exact (mem_powersetCard.mp ha).2
      exact hh T hb
    have hu' := card_le_card hu
    rw [levels_card] at hu'
    have he := card_union_add_card_inter A H
    have ha : A.card = (n-j).choose 2 := by simp [A,card_compl,hf S hs]
    apply le_trans (show (n-j).choose 2 - h ≤ (A ∩ H).card by omega)
    apply card_le_card_of_injOn (fun T => S ∪ T)
    · intro T ht
      obtain ⟨ha',hb⟩ := mem_inter.mp ht
      have hdis : Disjoint S T := by
        rw [disjoint_comm]
        exact disjoint_iff_ne.mpr fun x hx y hy hxy =>
          (mem_compl.mp ((mem_powersetCard.mp ha').1 hx)) (hxy.symm ▸ hy)
      exact mem_filter.mpr ⟨hc S hs T hb hdis,subset_union_left⟩
    intro T ht R hr e
    have d {T} (hT : T ∈ A ∩ H) : Disjoint S T :=
      disjoint_left.mpr fun x hx hy =>
        (mem_compl.mp ((mem_powersetCard.mp (mem_inter.mp hT).1).1 hy)) hx
    exact (union_sdiff_cancel_left (d ht)).symm.trans
      ((congrArg (fun z => z \ S) e).trans (union_sdiff_cancel_left (d hr)))
  · intro Z hz
    rw [← ho Z hz,← card_powersetCard]
    exact card_le_card fun S hs => mem_powersetCard.mpr
      ⟨(mem_filter.mp hs).2,hf S (mem_filter.mp hs).1⟩

theorem local_shadow (L : I → Parent K n) (s : Finset I) (i : I) (j h : ℕ)
    (hy : n.choose 2 - y (L i) ≤ h) :
    finrank K (slice (W L j) s i) * ((n-j).choose 2 - h) ≤
      finrank K (slice (M L (j+2)) s i) * (j+2).choose j := by
  rw [← leaders_card,← leaders_card (slice (M L (j+2)) s i)]
  exact count_shadow (fun _ hs => leader_size hs) (fun _ hs => leader_size hs)
    (fun _ hs => leader_size hs) (physical_cover L s i j)
    (by rw [leaders_card]; unfold y at hy; omega)

theorem joint_shadow [Fintype I] [LinearOrder I] (L : I → Parent K n) (j h : ℕ)
    (hy : ∀ i, n.choose 2 - y (L i) ≤ h) :
    width L j * ((n-j).choose 2 - h) ≤ finrank K (M L (j+2)) * (j+2).choose j := by
  change finrank K (W L j) * _ ≤ _
  rw [← slice_sum (W L j),← slice_sum (M L (j+2)),sum_mul,sum_mul]
  exact sum_le_sum fun i _ => local_shadow L _ i j h (hy i)

end PermAllN.Wave93
