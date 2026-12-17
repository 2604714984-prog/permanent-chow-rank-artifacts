module
public import PermAllN.Wave93.HighYClosure

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] {w : I → K} {L : I → Parent K n}

def project {V : Type*} [AddCommGroup V] [Module K V] (P : Finset I) :
    (I → V) →ₗ[K] (P → V) := LinearMap.pi fun i => LinearMap.proj i.val

theorem split_prefix {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (P : Finset I) (U : Submodule K (I → V)) :
    finrank K (U.map (project P)) + finrank K (killed U P) = finrank K U := by
  have he : killed U P = U ⊓ ker (project (K := K) P) := by
    ext x
    change (_ ∧ ∀ i ∈ P, x i = 0) ↔ _ ∧ (fun i : P => x i.val) = 0
    constructor
    · exact fun h => ⟨h.1,funext fun i => h.2 i i.property⟩
    · exact fun h => ⟨h.1,fun i hi => congrFun h.2 ⟨i,hi⟩⟩
  rw [he,← range_domRestrict]
  exact restrict_rank _ _

abbrev a (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  finrank K ((W L j).map (project P))

abbrev b (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  finrank K ((M L j).map (project P))

abbrev tailW (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  finrank K (killed (W L j) P)

abbrev tailM (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  finrank K (killed (M L j) P)

def residual (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  tailW L P j - tailM L P j

omit [Fintype I] in
theorem prefix_two (L : I → Parent K n) (P : Finset I) {i} (hi : i ∈ P) :
    y (L i) ≤ b L P 2 := by
  let H := (M L 2).map (project P)
  let f : Ambient K P n 2 →ₗ[K] Layer K (Fin n) 2 := LinearMap.proj ⟨i,hi⟩
  have h : Y (L i) ≤ H.map f := by
    rintro _ ⟨D,rfl⟩
    exact ⟨_,⟨_,⟨D,rfl⟩,rfl⟩,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_map_le f H)

theorem prefix_order (L : I → Parent K n) (P : Finset I) (j : ℕ) :
    b L P j ≤ a L P j ∧ tailM L P j ≤ tailW L P j :=
  ⟨Submodule.finrank_mono (Submodule.map_mono (root_le L j)),
    Submodule.finrank_mono (show killed (M L j) P ≤ killed (W L j) P from
      fun _ h => ⟨root_le L j h.1,h.2⟩)⟩

theorem full_residual (L : I → Parent K n) (j : ℕ) : residual L univ j = 0 := by
  have he : killed (W L j) univ = ⊥ := by
    rw [eq_bot_iff]
    exact fun x hx => show x = 0 from funext fun i => hx.2 i (mem_univ _)
  rw [residual,tailW,he,finrank_bot,Nat.zero_sub]

variable [CharZero K]

theorem prefix_equations (h : TrueTable w L) (P : Finset I) (j : ℕ) :
    width L j = a L P j + tailW L P j ∧
    a L P j + residual L P j = n.choose j ^ 2 + b L P j ∧
    tailM L P j + residual L P j = tailW L P j := by
  have h₁ : a L P j + tailW L P j = width L j := split_prefix P (W L j)
  have h₂ : b L P j + tailM L P j = finrank K (M L j) := split_prefix P (M L j)
  have h₃ : finrank K (M L j) + n.choose j ^ 2 = width L j := true_width h _
  have h₄ := (prefix_order L P j).2
  unfold residual
  omega

theorem tail_growth (L : I → Parent K n) (hl : ∀ i b, L i b ≠ 0) (P : Finset I)
    (j : ℕ) (hj : 2*j+2 ≤ n) : tailW L P j ≤ tailM L P (j+2) := by
  obtain ⟨r,hr,hg⟩ := common L hl
  let q : J K n 2 := ⟨r,hr⟩
  have hi : Function.Injective (jointStep L r j) := fun _ _ eq => funext fun i =>
    (hg i).inj (slotMap_support (L i) r) j hj (congrFun eq i)
  have h : (killed (W L j) P).map (jointStep L r j) ≤ killed (M L (j+2)) P := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨sends L q j ⟨x,hx.1,rfl⟩,fun i he => ?_⟩
    change stepMap _ _ (x i) = 0
    rw [hx.2 i he,map_zero]
  have he := Submodule.finrank_mono h
  rw [dim_map hi] at he
  exact he

theorem prefix_step (h : TrueTable w L) (hl : ∀ i b, L i b ≠ 0) (P : Finset I)
    (j : ℕ) (hj : 2*j+2 ≤ n) :
    width L j + n.choose (j+2)^2 + b L P (j+2) ≤ width L (j+2) + a L P j := by
  have := prefix_equations h P j
  have := prefix_equations h P (j+2)
  have := tail_growth L hl P j hj
  omega

theorem nonempty_prefix [DecidableEq I] (hn : 2 ≤ n) (h : TrueTable w L) (P : Finset I)
    (hb : (univ \ P).card < Dn n) : P.Nonempty := by
  by_contra hh
  rw [not_nonempty_iff_eq_empty.mp hh,sdiff_empty,card_univ] at hb
  exact hb.not_ge (bound_table hn h)

end PermAllN.Wave93
