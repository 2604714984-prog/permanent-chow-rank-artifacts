module
public import PermAllN.Wave93.Thin

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [DecidableEq I] {w : I → K} {L : I → Parent K n}

theorem tail_ortho (h : TrueTable w L) (P : Finset I) {k : ℕ} (hk : k ≤ n) :
    let S := univ \ P
    let u := fun i : S => w i
    ((killed (M L k) P).map (project S)).map (pairing u hk) ≤
      ((W L (n-k)).map (project S)).dualAnnihilator := by
  intro S u
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  apply (Submodule.mem_dualAnnihilator _).mpr
  rintro _ ⟨y,hy,rfl⟩
  have he := ((W L (n-k)).mem_dualAnnihilator _).mp (orthogonal h hk
    ⟨x,hx.1,rfl⟩) y hy
  let f := fun i => w i * PermExit1.top hk (x i) (y i)
  change ∑ i : S, f i = 0
  rw [← sum_subtype S (fun i => Iff.rfl) f]
  apply Eq.trans _ (show ∑ i, f i = 0 from he)
  refine sum_subset (subset_univ _) fun i hi hn => ?_
  have hi' : i ∈ P := by by_contra e; exact hn (mem_sdiff.mpr ⟨hi,e⟩)
  simp [f,hx.2 i hi']


theorem tail_cap (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (P : Finset I)
    {k t : ℕ} (hk : k+t=n) :
    a L (univ \ P) t + tailM L P k ≤ (univ \ P).card * n.choose t := by
  have hkn : k ≤ n := by omega
  obtain rfl : t = n-k := by omega
  let S := univ \ P
  let u := fun i : S => w i
  let V := (W L (n-k)).map (project S)
  have hh := Submodule.finrank_mono (tail_ortho h P hkn)
  rw [dim_map (pairing_inj (show ∀ i, u i ≠ 0 from fun i => hw i) hkn),
      killed_dim] at hh
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [ambient_dim,Fintype.card_coe] at he
  exact (Nat.add_le_add_left hh _).trans_eq he

omit [DecidableEq I] in
section
variable [CharZero K]

theorem tail_lower (h : TrueTable w L) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (k : ℕ) (hk : 2*k ≤ n+2) : arm (residual L P) k ≤ tailW L P k := by
  induction k using Nat.twoStepInduction with
  | zero => exact Nat.sub_le _ _
  | one => exact Nat.sub_le _ _
  | more j ih _ =>
    rw [arm_add]
    exact (Nat.add_le_add_right ((ih (by omega)).trans (tail_growth L hl P j (by omega))) _).trans_eq
      (prefix_equations h P (j+2)).2.2

def reverseCost (L : I → Parent K n) (P : Finset I) (k : ℕ) :=
  arm (residual L P) k - residual L P k

theorem reverse_le (h : TrueTable w L) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (k : ℕ) (hk : 2*k ≤ n+2) : reverseCost L P k ≤ tailM L P k := by
  have := tail_lower h hl P k hk
  have := (prefix_equations h P k).2.2
  unfold reverseCost
  omega

end
end PermAllN.Wave93
