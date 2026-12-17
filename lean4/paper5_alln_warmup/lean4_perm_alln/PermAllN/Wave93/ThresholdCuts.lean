module
public import PermAllN.Wave93.Thresholds

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {m : ℕ}

def active (T : Table K n m) : Finset (Fin m) := by
  classical
  exact univ.filter (Live T)

theorem active_iff (T : Table K n m) (i : Fin m) :
    i ∈ active T ↔ Live T i := by
  classical
  simp [active]

abbrev parents (T : Table K n m) := fun i : active T => T.L i
abbrev weights (T : Table K n m) := fun i : active T => T.w i

theorem reduced (T : Table K n m) (h : TrueTable T.w T.L) :
    TrueTable (weights T) (parents T) ∧ (∀ i, weights T i ≠ 0) ∧
    (∀ i b, parents T i b ≠ 0) ∧ Fintype.card (active T) ≤ m := by
  refine ⟨?_,fun i => ((active_iff T _).mp i.property).1,
    fun i => ((active_iff T _).mp i.property).2,?_⟩
  · obtain ⟨s,hs,he⟩ := delete_zero T.w T.L
    have e : s = active T := Finset.ext fun i => (hs i).trans (active_iff T i).symm
    subst s
    exact he.trans h
  rw [Fintype.card_coe]
  simpa using card_le_univ (active T)

def high (L : I → Parent K n) [Fintype I] (k : ℕ) :=
  univ.filter (fun i => k ≤ y (L i))

def below (T : Table K n m) (k : ℕ) :=
  (univ \ high (parents T) k).card

theorem high_y [Fintype I] (L : I → Parent K n) (k : ℕ) :
    ∀ i ∈ high L k, k ≤ y (L i) := fun _ hi => (mem_filter.mp hi).2

theorem below_eq (T : Table K n m) (k : ℕ) :
    below T (k+1) = (univ.filter (fun i : active T => y (T.L i) ≤ k)).card := by
  unfold below
  congr 1
  ext i
  simp [high,parents]

variable [CharZero K]

theorem cut_alt (T : Table K n m) (h : TrueTable T.w T.L) (hn : 2 ≤ n)
    (k c : ℕ) (hc : c ≤ Dn n)
    (R : Finset (active T) → Prop)
    (pay : ∀ P : Finset (active T), P.Nonempty → (∀ i ∈ P, k ≤ y (parents T i)) →
      R P → m < Fintype.card (active T)) :
    c ≤ below T k ∨ ((high (parents T) k).Nonempty ∧ ¬ R (high (parents T) k)) := by
  by_cases e : c ≤ below T k
  · exact .inl e
  have g := reduced T h
  have hp := nonempty_prefix hn g.1 (high (parents T) k) ((lt_of_not_ge e).trans_le hc)
  exact .inr ⟨hp,fun hr => (pay _ hp (high_y _ _) hr).not_ge g.2.2.2⟩

theorem Perm11_cut_alternatives (T : Table K 11 945) (h : TrueTable T.w T.L) :
    let L := parents T
    let P := high L 47
    let Q := high L 46
    (395 ≤ below T 47 ∨ P.Nonempty ∧ (¬ rates47 L P ∨ ¬ limits L P 13 614 7942 41649)) ∧
    (329 ≤ below T 46 ∨ Q.Nonempty ∧ (¬ rates46 L Q ∨ ¬ limits L Q 7 382 5535 31401)) := by
  intro L P Q
  obtain ⟨ht,hw,hl,_⟩ := reduced T h
  constructor
  · have e := cut_alt T h (by decide) 47 395 (by rw [Dn_11]; decide)
      (fun S => rates47 L S ∧ limits L S 13 614 7942 41649)
      (fun S hs hy g => (threshold47 ht hw hl S hs hy).2 g.2 g.1)
    exact e.imp_right fun g => ⟨g.1,not_and_or.mp g.2⟩
  · have e := cut_alt T h (by decide) 46 329 (by rw [Dn_11]; decide)
      (fun S => rates46 L S ∧ limits L S 7 382 5535 31401)
      (fun S hs hy g => threshold46 ht hw hl S hs hy g.2 g.1)
    exact e.imp_right fun g => ⟨g.1,not_and_or.mp g.2⟩

theorem Perm10_cut_alternative (T : Table K 10 m) (h : TrueTable T.w T.L) (hm : m < 512) :
    let L := parents T
    let P := high L 38
    73 ≤ below T 38 ∨ P.Nonempty ∧ ¬ (rates38 L P ∧ residual L P 2 ≤ 19) := by
  obtain ⟨ht,hw,hl,_⟩ := reduced T h
  exact cut_alt T h (by decide) 38 73 (by rw [Dn_10]; decide)
    (fun S => rates38 (parents T) S ∧ residual (parents T) S 2 ≤ 19)
    (fun S hs hy g => hm.trans_le (threshold38 ht hw hl S hs hy g.2 g.1))

theorem Perm11_cut_alternative (T : Table K 11 m) (h : TrueTable T.w T.L) (hm : m < 1024) :
    let L := parents T
    let P := high L 47
    24 ≤ below T 47 ∨ P.Nonempty ∧ ¬ (rates47 L P ∧ limits L P 0 0 2 125) := by
  obtain ⟨ht,hw,hl,_⟩ := reduced T h
  exact cut_alt T h (by decide) 47 24 (by rw [Dn_11]; decide)
    (fun S => rates47 (parents T) S ∧ limits (parents T) S 0 0 2 125)
    (fun S hs hy g => hm.trans_le ((threshold47 ht hw hl S hs hy).1 g.2 g.1))

theorem Perm12_cut_alternative (T : Table K 12 m) (h : TrueTable T.w T.L) (hm : m < 2048) :
    let L := parents T
    let P := high L 58
    105 ≤ below T 58 ∨ P.Nonempty ∧
      ¬ (rates58 L P ∧ residual L P 1 = 0 ∧ residual L P 3 ≤ 67) := by
  obtain ⟨ht,hw,hl,_⟩ := reduced T h
  exact cut_alt T h (by decide) 58 105 (by rw [Dn_12]; decide)
    (fun S => rates58 (parents T) S ∧ residual (parents T) S 1 = 0 ∧ residual (parents T) S 3 ≤ 67)
    (fun S _ _ g => hm.trans_le (threshold58 ht hw hl S g.2.1 g.2.2 g.1))

end PermAllN.Wave93
