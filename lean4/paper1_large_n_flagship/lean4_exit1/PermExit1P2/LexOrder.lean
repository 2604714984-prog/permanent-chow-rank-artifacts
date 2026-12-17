module

public import PermExit1P2.LexChoice

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s : ℕ}

namespace Lex
open Initial
variable {Y : Space K n s} {R P S : Flags n} {r : History n} {i : Fin n}

variable {a : ℝ} {X : Space K n 1} {Z : Space K n (s+1)} {v : Cursor K n s} {d : ℕ}


variable {μ : Law K n s}

theorem selectOrder (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) {z : ℝ} (hz : 0 ≤ z)
    (h : On X R μ) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (k : potential L a d R μ ≤ d*z) :
    ∃ r : History n, r.Nodup ∧ r.toFinset=Rᶜ ∧
      μ (amount r)+nullity L R ≤ 34*n*(n*z) := by
  induction d using Nat.strong_induction_on generalizing R μ with
  | ind d ih =>
    by_cases b : bill μ ≤ 2*n*z
    · have dd : (d:ℝ) ≤ depth n a := by exact_mod_cast (show d ≤ depth n a by omega)
      have dep : (d:ℝ) ≤ n := by linarith [p.numbers.2.1,Nat.cast_nonneg (α:=ℝ) d]
      have u := k.trans (mul_le_mul_of_nonneg_right dep hz)
      refine ⟨Rᶜ.toList,nodup_toList _,toList_toFinset _,(h.last m law p ht hd (by simp)).trans ?_⟩
      linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) n),
        mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n)]
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.cast_succ] at k
      obtain ⟨i,hi,y⟩ := h.choose m law p ht hz k (lt_of_not_ge b)
      have nh := h.next p (by omega) hi
      have nt : (insert i R).card+d ≤ depth n a := by rw [card_insert_of_notMem hi];omega
      have pos : 0 < d := by
        have q := ((reservePos _ _ _ _).trans (nh.lower m law p nt)).trans_lt y
        by_contra! f
        simp [show d=0 by omega] at q
      obtain ⟨u,hu,r,w⟩ := ih d (by omega) nh nt pos y.le
      refine ⟨i::u,List.nodup_cons.mpr ⟨?_,hu⟩,?_,(h.first m p (by omega) hi ?_).trans w⟩
      · rw [← List.mem_toFinset,r];simp
      · rw [List.toFinset_cons,r]
        ext j
        by_cases e : j=i <;> simp [e,hi]
      rw [r,union_compl]

theorem initialOrder (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (inc : acts X ∅ Y Z) :
    ∃ r : History n, r.Nodup ∧ r.toFinset=univ ∧
      amount r (start Y Z) ≤ 34*n*(n*((density Z-density Y+
        7*reserve L a (depth n a) ∅)/depth n a)) := by
  let μ : Law K n s := LinearMap.proj (start Y Z)
  have h : On X ∅ μ := ⟨fun _ => rfl,fun g => g _ (rootValid inc)⟩
  have ht : (∅ : Flags n).card+depth n a ≤ depth n a := by simp
  have w := (reservePos _ _ _ _).trans (h.lower m law p ht)
  have hd := p.positive
  have e : 0 < (depth n a:ℝ) := by exact_mod_cast hd
  obtain ⟨r,hr,un,k⟩ := selectOrder m law p (div_nonneg w e.le) h ht hd
    (by rw [mul_div_cancel₀ _ e.ne'])
  have g : potential L a (depth n a) ∅ μ = density Z-density Y+7*reserve L a (depth n a) ∅ := by
    change (start Y Z).gap 1+_ = _
    simp [start,Cursor.gap,Cursor.level,Cursor.occupation,Cursor.m,density]
  rw [g] at k
  refine ⟨r,hr,by simpa using un,?_⟩
  exact (le_add_of_nonneg_right (nullityNonneg L ∅)).trans k

