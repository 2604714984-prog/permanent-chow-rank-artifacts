module

public import PermExit1P2.LexRead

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


abbrev Law (K : Type u) [Field K] (n s : ℕ) := (Cursor K n s → ℝ) →ₗ[ℝ] ℝ

structure On (X : Space K n 1) (R : Flags n) (μ : Law K n s) : Prop where
  const : ∀ c : ℝ, μ (fun _ => c) = c
  mono : ∀ {f g}, (∀ v, Valid X R v → f v ≤ g v) → μ f ≤ μ g

def update (μ : Law K n s) (i : Fin n) : Law K n s := μ.comp ({
  toFun := branch i
  map_add' := by intro f g;funext v;simp [branch,mixMean];ring
  map_smul' := by intro a f;funext v;simp [branch,mixMean];ring } :
  (Cursor K n s → ℝ) →ₗ[ℝ] (Cursor K n s → ℝ))

variable {μ : Law K n s}

theorem On.next (h : On X R μ) (p : Room n s a) (ht : R.card ≤ depth n a) (hi : i ∉ R) :
    On X (insert i R) (update μ i) := by
  constructor
  · intro c
    change μ (branch i (fun _ => c)) = c
    rw [show branch i (fun _ : Cursor K n s => c) = fun _ => c by
      funext;unfold branch mixMean;ring,h.const]
  intro f g k
  apply h.mono (f:=branch i f) (g:=branch i g)
  intro v hv
  obtain ⟨_,lo,up,_⟩ := hv.room p ht
  have l := hv.next lo i hi
  have q : 0 ≤ v.fraction := by unfold Cursor.fraction;positivity
  have m : (0:ℝ)<v.m := by exact_mod_cast (show 0 < v.m by omega)
  have z : v.fraction ≤ 1 := (div_le_one m).mpr
    (by exact_mod_cast (show v.occupation ≤ v.m by omega))
  exact add_le_add (mul_le_mul_of_nonneg_left (k _ (l true)) q)
    (mul_le_mul_of_nonneg_left (k _ (l false)) (sub_nonneg.mpr z))

def potential (L : Parent K n) (a : ℝ) (d : ℕ) (R : Flags n) (μ : Law K n s) :=
  μ (gap 1)+7*reserve L a d R

def bill (μ : Law K n s) := μ (siteMean stake)

theorem On.lower (h : On X R μ) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) :
    reserve L a d R ≤ potential L a d R μ := by
  have w := h.mono (f:=fun _ => 0) (g:=fun v => gap 1 v+reserve L a d R)
    (fun _ hv => hv.low m law p ht)
  rw [h.const,expectAdd,h.const] at w
  unfold potential
  linarith [reservePos L a d R]

theorem On.first (h : On X R μ) (m : matchesRank L X) (p : Room n s a)
    (ht : R.card ≤ depth n a) (hi : i ∉ R) (e : insert i R ∪ r.toFinset=univ) :
    μ (amount (i::r)) + nullity L R ≤ update μ i (amount r)+nullity L (insert i R) := by
  have w := h.mono (f:=fun v => amount (i::r) v + nullity L R)
    (g:=fun v => branch i (amount r) v+nullity L (insert i R)) (fun _ hv => hv.readCost m p ht hi e)
  rw [expectAdd,expectAdd,h.const,h.const] at w
  exact w

theorem On.last (h : On X R μ) (m : matchesRank L X) (law : Neighbor X s)
    (p : Room n s a) (ht : R.card+d ≤ depth n a) (hd : 0 < d)
    (e : R ∪ r.toFinset=univ) :
    μ (amount r)+nullity L R ≤ n*(4*bill μ+26*potential L a d R μ) := by
  have w := h.mono (f:=amount r) (g:=fun v =>
      n*(4*siteMean stake v+25*(gap 1 v+7*reserve L a d R)))
    (fun _ hv => (hv.terminal m law p ht hd (by rw [hv.read];exact e)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (hv.meanCharge L p ht) (by norm_num))) (by positivity)))
  rw [expectScale,expectAdd,expectScale,expectScale,expectAdd,h.const] at w
  have y := (pinned p L ht).trans (mul_le_mul_of_nonneg_left (h.lower m law p ht) (by positivity))
  unfold bill potential at *
  linarith only [w,y]

