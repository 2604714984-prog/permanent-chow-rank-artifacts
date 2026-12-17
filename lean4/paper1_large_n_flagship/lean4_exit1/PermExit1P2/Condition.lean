module

public import PermExit1P2.Flow

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset

theorem splitUniform {n : ℕ} (S : Finset (Fin n)) (F : Finset (Fin n) → ℝ)
    (i : Fin n) (hi : i ∈ S) (k : ℕ) (lo : 0 < k) (up : k < S.card) :
    fixedMean S F k = mixMean ((k:ℝ)/S.card)
      (fixedMean (S.erase i) (fun T => F (insert i T)) (k-1))
      (fixedMean (S.erase i) F k) := by
  unfold fixedMean
  rw [card_erase_of_mem hi, splitWeight S.card k lo up,pinSum _ F _ hi,Nat.sub_add_cancel lo]
  have e : powersetCard k (S.erase i) = (S.powersetCard k).filter (fun T => i ∉ T) := by
    ext T
    simp only [mem_powersetCard,subset_erase,mem_filter]
    tauto
  rw [e,sum_filter_add_sum_filter_not]

theorem fixedCongr {n : ℕ} {S : Finset (Fin n)} {F G : Finset (Fin n) → ℝ} {k : ℕ}
    (h : ∀ T ⊆ S, F T = G T) : fixedMean S F k = fixedMean S G k := by
  unfold fixedMean
  rw [sum_congr rfl (fun T ht => h T (mem_powersetCard.mp ht).1)]

universe u
variable {K : Type u} [Field K] {n s : ℕ}
abbrev Observable (K : Type u) [Field K] (n s : ℕ) := Cursor K n s → Finset (Fin n) → ℝ

def conditionalMean (f : Observable K n s) (v : Cursor K n s) :=
  fixedMean v.Rᶜ (fun T => f v (v.hits ∪ T)) v.occupation

namespace Flow
variable (w : Flow K n s)

def query (f : Observable K n s) (v : Cursor K n s) (W : Finset (Fin n)) :=
  f (v.next w.L w.cfg w.table (fun i => decide (i ∈ W))) W

theorem readConditional (v : Cursor K n s) (f : Observable K n s)
    (i : Fin n) (hi : i ∈ v.free) (lo : 0 < v.occupation) (up : v.occupation < v.m) :
    fixedMean v.Rᶜ (fun T => f (v.read i hi (decide (i ∈ v.hits ∪ T)) w.L w.cfg) (v.hits ∪ T))
        v.occupation =
    mixMean (v.occupation/(v.m:ℝ))
      (conditionalMean f (v.read i hi true w.L w.cfg))
      (conditionalMean f (v.read i hi false w.L w.cfg)) := by
  have hn : i ∉ v.R := fun h => mem_compl.mp hi (mem_union_left _ h)
  have hh : i ∉ v.hits := fun h => hn (v.subset h)
  have he : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have e : (insert i v.R)ᶜ = v.Rᶜ.erase i := by ext j;simp
  rw [splitUniform _ _ i (mem_compl.mpr hn) _ lo (he.symm ▸ up), he]
  have hc : (v.read i hi true w.L w.cfg).occupation = v.occupation-1 := by
    simp only [Cursor.occupation,Cursor.read,ite_true,card_insert_of_notMem hh]
    omega
  unfold conditionalMean
  rw [hc]
  simp only [show (v.read i hi true w.L w.cfg).R = insert i v.R from rfl,
    show (v.read i hi false w.L w.cfg).R = insert i v.R from rfl,e]
  refine congrArg₂ (mixMean _) (fixedCongr ?_) (fixedCongr ?_)
  · intro T _
    rw [decide_eq_true (mem_union_right _ (mem_insert_self _ _)), union_insert,
      ← insert_union]
    rfl
  · intro T hT
    rw [decide_eq_false (by simp [hh,(subset_erase.mp hT).2] : i ∉ v.hits ∪ T)]
    rfl

variable {w} {T b : ℕ}
theorem valid.nextConditional (h : w.valid b T) {t : ℕ} (ht : t < T)
    (v) (hv : w.reached t v) (f : Observable K n s) :
    conditionalMean (w.query f) v = w.transition (conditionalMean f) v := by
  unfold transition child θ act
  unfold conditionalMean query
  unfold Cursor.next
  split
  · next ha => simp [ha,mixMean,Cursor.frozen,Cursor.occupation]
  · next i ha => simp [ha,mixMean,Cursor.skip,Cursor.occupation]
  · next i ha =>
      have hb := h t ht v hv i ha
      simp only [ha]
      exact w.readConditional v f i (v.fresh w.L w.cfg w.table (Or.inl ha)) hb.lower
        (by have := hb.upper;omega)

def follow (w : Flow K n s) (W : Finset (Fin n)) : ℕ → Cursor K n s
  | 0 => w.root
  | t+1 => (follow w W t).next w.L w.cfg w.table (fun i => decide (i ∈ W))

theorem valid.disintegrate (h : w.valid b T) (t : ℕ) (ht : t ≤ T) (f : Observable K n s) :
    conditionalMean (fun _ W => f (w.follow W t) W) w.root = w.mean t (conditionalMean f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    change conditionalMean (fun _ W => w.query f (w.follow W t) W) w.root = _
    rw [ih (by omega),mean]
    exact le_antisymm
      (h.mono (by omega) _ _ fun v hv => (h.nextConditional ht v hv f).le)
      (h.mono (by omega) _ _ fun v hv => (h.nextConditional ht v hv f).ge)

theorem valid.feasible (h : w.valid b T) (hu : w.root.occupation ≤ w.root.m)
    (t : ℕ) (ht : t ≤ T) (v) (hv : w.reached t v) : v.occupation ≤ v.m := by
  induction t generalizing v with
  | zero => rw [reached] at hv; rwa [hv]
  | succ t ih =>
    obtain ⟨z,a,hz,rfl⟩ := hv
    have g := ih (by omega) z hz
    unfold child Cursor.next
    split
    · exact g
    · exact g
    · next i ha =>
      have hg := (h t ht z hz i ha).upper
      have hi := z.fresh w.L w.cfg w.table (Or.inl ha)
      have hn : i ∉ z.R := fun h => mem_compl.mp hi (mem_union_left _ h)
      have hh : i ∉ z.hits := fun h => hn (z.subset h)
      unfold Cursor.occupation Cursor.m at hg
      cases a <;> simp [Cursor.occupation, Cursor.m, Cursor.read, card_insert_of_notMem hn,
        card_insert_of_notMem hh] <;> omega

theorem valid.bottomLaw (h : w.valid b T) (hu : w.root.occupation ≤ w.root.m)
    (t : ℕ) (ht : t ≤ T) (f : Cursor K n s → ℝ) :
    conditionalMean (fun _ W => f (w.follow W t)) w.root = w.mean t f := by
  have g : ∀ v, w.reached t v → conditionalMean (fun v _ => f v) v = f v := by
    intro v hv
    have hp : v.occupation ≤ v.Rᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      exact h.feasible hu t ht v hv
    have hc : (v.Rᶜ.card.choose v.occupation:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hp).ne'
    rw [conditionalMean,fixedMean,sum_const,nsmul_eq_mul,card_powersetCard,mul_div_cancel_left₀ _ hc]
  have eq := h.disintegrate t ht (fun v _ => f v)
  exact eq.trans (le_antisymm (h.mono ht _ _ fun v hv => (g v hv).le)
    (h.mono ht _ _ fun v hv => (g v hv).ge))

end Flow

variable [CharZero K] {L : Parent K n} {n2 : 2 ≤ n} {I : P2BridgeInterface K n}
    {A : LocalInput I L n2} {B : StrictMax A} {cfg : TreeConfig n}

theorem ReadTree.follow_run (tree : ReadTree A B cfg) (ω : Sample n A.s) (t : ℕ) :
    (tree.flow ω.1).follow ω.2.val t = tree.run ω t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Flow.follow,run,ih];rfl

theorem ReadTree.answerLaw (tree : ReadTree A B cfg) (ξ : Flags n) {b T : ℕ}
    (h : (tree.flow ξ).valid b T) (t : ℕ) (ht : t ≤ T) (f : Cursor K n A.s → ℝ) :
    fixedMean univ (fun W => f ((tree.flow ξ).follow W t)) A.s = (tree.flow ξ).mean t f := by
  have hu : (tree.flow ξ).root.occupation ≤ (tree.flow ξ).root.m := by
    simp [flow,root,Cursor.m,Cursor.occupation]
    have := A.valid.1
    omega
  simpa only [conditionalMean,flow,root,Cursor.occupation,compl_empty,empty_union,card_empty,
    Nat.sub_zero] using h.bottomLaw hu t ht f
