module
public import PermAllN.Wave93B.Rates47
public import PermAllN.Wave93B.Selection

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

variable {K I : Type*} [Field K] [CharZero K] [Fintype I] [DecidableEq I]
  {w : I → K} {L : I → Parent K 11}

theorem cut394 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hy : ∀ i ∈ P, 47 ≤ y (L i)) (hb : (univ \ P).card ≤ 394) :
    946 ≤ Fintype.card I := by
  obtain ⟨i,hi⟩ := nonempty_prefix (by decide) h P (by rw [Dn_11];omega)
  have := (hy i hi).trans (prefix_two L P hi)
  have := sources11 h P
  have := cap11 h hw hl P
  have := prefix47 P hy
  have e := limits394 h hw hl P hb
  unfold limits at e
  omega

theorem cut328 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hy : ∀ i ∈ P, 46 ≤ y (L i)) (hb : (univ \ P).card ≤ 328) :
    946 ≤ Fintype.card I := by
  obtain ⟨i,hi⟩ := nonempty_prefix (by decide) h P (by rw [Dn_11];omega)
  have := (hy i hi).trans (prefix_two L P hi)
  have := sources11 h P
  have := cap11 h hw hl P
  have e := rates46_proved P hy
  unfold rates46 at e
  have := bound_11_328_1 h hw hl P hb
  have := bound_11_328_2 h hw hl P hb
  have := bound_11_328_3 h hw hl P hb
  have := bound_11_328_4 h hw hl P hb
  omega

theorem Perm11_395_329_necessary (T : Table K 11 945) (h : TrueTable T.w T.L) :
    395 ≤ below T 47 ∧ 329 ≤ below T 46 := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  constructor
  · by_contra! he
    have := cut394 ht hw hl _ (high_y _ _) (show below T 47 ≤ 394 by omega)
    omega
  by_contra! he
  have := cut328 ht hw hl _ (high_y _ _) (show below T 46 ≤ 328 by omega)
  omega

end PermAllN.Wave93B

