module

public import PermExit1P2.PrefixDepth

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}
variable {s b t : ℕ} {c : ℝ}

namespace Initial

variable [CharZero K] {I : P2BridgeInterface K n} {n2 : 2 ≤ n} {A : LocalInput I L n2}
    {Y : Space K n A.s} {v : Cursor K n A.s} {R : Flags n} {r : History n}

def within {α : Type} (S : Finset α) (f : α → ℝ) (B : ℝ) : Prop :=
  (∀ r ∈ S, 0 ≤ f r) ∧ avg S f ≤ B

theorem combine {α : Type} {S : Finset α} (hs : S.Nonempty) {f g h k : α → ℝ}
    {u v w x : ℝ} (a : within S f u) (d : within S g v)
    (e : within S h w) (l : within S k x) :
    ∃ r ∈ S, f r ≤ 4*u ∧ g r ≤ 4*v ∧ h r ≤ 4*w ∧ k r ≤ 4*x := by
  let cost : Fin 4 → α → ℝ
    | 0 => f
    | 1 => g
    | 2 => h
    | _ => k
  let cap : Fin 4 → ℝ
    | 0 => u
    | 1 => v
    | 2 => w
    | _ => x
  have m : ∀ i, within S (cost i) (cap i) := by
    intro i
    have z : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases z with rfl|rfl|rfl|rfl
    · exact a
    · exact d
    · exact e
    exact l
  have p : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr hs
  obtain ⟨r,hr,t⟩ := simultaneousFour S hs cost cap (fun i => (m i).1)
    (fun i => (avgNonneg _ (m i).1).trans (m i).2) (fun i => by
      rw [mul_comm];exact (div_le_iff₀ p).mp (m i).2)
  exact ⟨r,hr,t 0,t 1,t 2,t 3⟩

theorem extendOrder (h : r ∈ orders n t) :
    ∃ perm : History n, perm.Nodup ∧ perm.toFinset=univ ∧ perm.take t = r.reverse := by
  obtain ⟨a,d,_⟩ := ordered r h
  refine ⟨r.reverse ++ (rest r).toList,List.nodup_append.mpr
    ⟨List.nodup_reverse.mpr a,nodup_toList _,?_⟩,?_,?_⟩
  · intro i hi j hz e
    subst j
    exact mem_compl.mp (mem_toList.mp hz) (List.mem_toFinset.mpr (List.mem_reverse.mp hi))
  · simp [rest]
  rw [← d,← List.length_reverse (as:=r),List.take_left]

def FourCaps (A : LocalInput I L n2) (Y : Space K n A.s) (b : ℕ) (c : ℝ)
    (t : ℕ) (r : History n) : Prop :=
  let P := pot A Y b c 0
  totalMean L r.toFinset (halfSample n c) ≤ 4*w₀ L c ∧
    answers A Y r (bill L b c) ≤ 24*power n 1 20*P ∧
    answers A Y r (absGap b) ≤ 8*P ∧ pathFee A Y b c r ≤ 16*t*P

theorem fourAtOnce (p : PrefixScale n b c) (w : prefixRoom n b c) (laws : P2SliceInterface A)
    (Y : Space K n A.s) (hd : 22*b ≤ p.drift) :
    ∃ t ∈ depths n, ∃ r ∈ orders n t, FourCaps A Y b c t r := by
  obtain ⟨t,ht,h⟩ := depthChoice p w laws Y hd
  have u := (mem_Ico.mp ht).2.le
  obtain ⟨v,d,e,l⟩ := bound p
  have g := (estimates p w laws Y hd).1 t u
  have i : within (orders n t) (fun r => totalMean L r.toFinset (halfSample n c)) (w₀ L c) := by
    refine ⟨fun r _ => totalPos _ _ _,?_⟩
    rw [totalOrder L t _ (by omega)]
    exact totalMono L ∅ (by omega) (by omega) (by simpa using e)
  obtain ⟨r,hr,m,j,f,k⟩ := combine (ordersNE (show t ≤ n by omega)) i
    (g:=fun r => answers A Y r (bill L b c))
    (h:=fun r => answers A Y r (absGap b)) (k:=pathFee A Y b c)
    ⟨fun _ hr => billPos p laws Y hr u,h⟩
    ⟨fun _ hr => answerPos p laws hr u (fun _ _ => abs_nonneg _),g.2.1.trans g.2.2⟩
    ⟨fun _ hr => pathPos p laws Y hr u,pathCap p w laws Y hd u⟩
  exact ⟨t,ht,r,hr,m,by linarith only [j],by linarith only [f],by linarith only [k]⟩

