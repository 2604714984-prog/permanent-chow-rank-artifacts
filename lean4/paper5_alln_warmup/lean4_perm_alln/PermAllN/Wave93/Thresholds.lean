module
public import PermAllN.Wave93.Prefix

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable [Fintype I] [CharZero K] {w : I → K} {L : I → Parent K n}

theorem pair_cap (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (P : Finset I)
    {k l : ℕ} (hk : k+l=n) :
    b L P k + b L P l + tailM L P k + tailM L P l + n.choose k^2 ≤
      Fintype.card I * n.choose k := by
  have := complementary h hw hk
  have := prefix_equations h P k
  have e := prefix_equations h P l
  rw [show n.choose l = n.choose k from by
    rw [show l = n-k by omega,Nat.choose_symm (by omega)]] at e
  omega

theorem two_tail (h : TrueTable w L) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) {j : ℕ} (hj : 2*(j+2)+2 ≤ n) :
    residual L P j + residual L P (j+2) ≤ tailM L P (j+4) := by
  have := prefix_equations h P j
  have := prefix_equations h P (j+2)
  have := tail_growth L hl P j (by omega)
  have e : tailW L P (j+2) ≤ tailM L P (j+4) := tail_growth L hl P _ hj
  omega

def rates47 (L : I → Parent K 11) (P : Finset I) :=
    14 * (a L P 3 + 14 * a L P 1) ≤ 5 * b L P 5 + 14 * b L P 3 ∧
    7 * (a L P 4 + 6 * a L P 2) ≤ 5 * b L P 6 + 7 * b L P 4

def rates46 (L : I → Parent K 11) (P : Finset I) :=
    129 * a L P 1 ≤ 10 * b L P 3 ∧ 123 * a L P 2 ≤ 23 * b L P 4 ∧
    112 * a L P 3 ≤ 43 * b L P 5 ∧ 56 * a L P 4 ≤ 41 * b L P 6

def limits (L : I → Parent K n) (P : Finset I) (v₁ v₂ v₃ v₄ : ℕ) :=
    residual L P 1 ≤ v₁ ∧ residual L P 2 ≤ v₂ ∧
    residual L P 3 ≤ v₃ ∧ residual L P 4 ≤ v₄

section Eleven
variable {L : I → Parent K 11}

theorem cap11 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) :
    b L P 5 + b L P 6 + residual L P 1 + residual L P 2 + residual L P 3 + residual L P 4
      + 213444 ≤ Fintype.card I * 462 := by
  have e : b L P 5 + b L P 6 + tailM L P 5 + tailM L P 6 + 213444 ≤
      Fintype.card I * 462 := pair_cap h hw P (by decide : 5+6=11)
  have a₁ : residual L P 1 + residual L P 3 ≤ tailM L P 5 :=
    two_tail h hl P (j := 1) (by decide)
  have a₂ : residual L P 2 + residual L P 4 ≤ tailM L P 6 :=
    two_tail h hl P (j := 2) (by decide)
  omega

theorem sources11 (h : TrueTable w L) (P : Finset I) :
    a L P 1 + residual L P 1 ≥ 121 ∧
    a L P 2 + residual L P 2 = 3025 + b L P 2 ∧
    a L P 3 + residual L P 3 = 27225 + b L P 3 ∧
    a L P 4 + residual L P 4 = 108900 + b L P 4 := by
  have e : a L P 1 + residual L P 1 = 121 + b L P 1 := (prefix_equations h P 1).2.1
  exact ⟨by omega,(prefix_equations h P 2).2.1,(prefix_equations h P 3).2.1,
    (prefix_equations h P 4).2.1⟩

theorem threshold47 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hp : P.Nonempty) (hy : ∀ i ∈ P, 47 ≤ y (L i)) :
    (limits L P 0 0 2 125 → rates47 L P → 1024 ≤ Fintype.card I) ∧
    (limits L P 13 614 7942 41649 → rates47 L P → 946 ≤ Fintype.card I) := by
  obtain ⟨i,hi⟩ := hp
  have := (hy i hi).trans (prefix_two L P hi)
  have := sources11 h P
  have := cap11 h hw hl P
  constructor <;> intro a b <;> unfold limits at a <;> unfold rates47 at b <;> omega

theorem threshold46 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0)
    (P : Finset I) (hp : P.Nonempty) (hy : ∀ i ∈ P, 46 ≤ y (L i))
    (hr : limits L P 7 382 5535 31401) (hg : rates46 L P) : 946 ≤ Fintype.card I := by
  obtain ⟨i,hi⟩ := hp
  have := (hy i hi).trans (prefix_two L P hi)
  have := sources11 h P
  have := cap11 h hw hl P
  unfold limits at hr
  unfold rates46 at hg
  have t₃ : 1471 + 7 ≤ b L P 3 + residual L P 1 := by omega
  have t₄ : 14380 + 382 ≤ b L P 4 + residual L P 2 := by omega
  have t₅ : 60327 + 7 + 5535 ≤ b L P 5 + residual L P 1 + residual L P 3 := by omega
  have t₆ : 125495 + 382 + 31401 ≤ b L P 6 + residual L P 2 + residual L P 4 := by omega
  omega

end Eleven


def rates38 (L : I → Parent K 10) (P : Finset I) :=
  28 * a L P 2 + 3 * a L P 4 ≤ 6 * b L P 4 + 3 * b L P 6

def rates58 (L : I → Parent K 12) (P : Finset I) :=
  18 * (11 * a L P 3 + 197 * a L P 1) ≤ 55 * b L P 5 + 198 * b L P 3

theorem threshold38 {L : I → Parent K 10} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hp : P.Nonempty) (hy : ∀ i ∈ P, 38 ≤ y (L i))
    (hr : residual L P 2 ≤ 19) (hg : rates38 L P) : 512 ≤ Fintype.card I := by
  obtain ⟨i,hi⟩ := hp
  have := (hy i hi).trans (prefix_two L P hi)
  have c : b L P 4 + b L P 6 + tailM L P 4 + tailM L P 6 + 44100 ≤
      Fintype.card I * 210 := pair_cap h hw P (by decide : 4+6=10)
  have t : residual L P 2 + residual L P 4 ≤ tailM L P 6 :=
    two_tail h hl P (j := 2) (by decide)
  have e : a L P 2 + residual L P 2 = 2025 + b L P 2 := (prefix_equations h P 2).2.1
  have f : a L P 4 + residual L P 4 = 44100 + b L P 4 := (prefix_equations h P 4).2.1
  have g : tailW L P 2 ≤ tailM L P 4 := tail_growth L hl P 2 (by decide)
  have := (prefix_equations h P 2).2.2
  unfold rates38 at hg
  omega

theorem threshold58 {L : I → Parent K 12} (h : TrueTable w L)
    (hw : ∀ i, w i ≠ 0) (hl : ∀ i u, L i u ≠ 0) (P : Finset I)
    (hr : residual L P 1 = 0) (hs : residual L P 3 ≤ 67) (hg : rates58 L P) :
    2048 ≤ Fintype.card I := by
  have c : width L 5 + width L 7 ≤ Fintype.card I * 792 + 627264 :=
    complementary h hw (by decide : 5+7=12)
  have d : width L 5 + 627264 ≤ width L 7 := (steps h hl 5).1 (by decide)
  have t : residual L P 1 + residual L P 3 ≤ tailM L P 5 :=
    two_tail h hl P (j := 1) (by decide)
  have e : a L P 1 + residual L P 1 = 144 + b L P 1 := (prefix_equations h P 1).2.1
  have f : a L P 3 + residual L P 3 = 48400 + b L P 3 := (prefix_equations h P 3).2.1
  have g : b L P 5 + tailM L P 5 = finrank K (M L 5) := split_prefix P (M L 5)
  have i : finrank K (M L 5) + 627264 = width L 5 := true_width h 5
  unfold rates58 at hg
  omega

end PermAllN.Wave93
