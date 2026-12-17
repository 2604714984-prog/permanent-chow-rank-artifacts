module

public import PermExit1.MergeUnweighted
public import PermExit1.MergeFinish

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.TopLevel
open PermExit1 PermExit1.F4_0 Finset Perm86.Merge
open PermExit1.F4_Chi.Kernel
universe u v
variable (K : Type u) [Field K] [CharZero K] (n : ℕ)

def N_M := max N_T.{u} (Classical.choose (PermExit1P3.eventuallyM W.actualW.{u}))
def N_W := N_M.{u}

theorem N_M_spec : 3 ≤ N_M.{u} ∧ ∀ n ≥ N_M.{u}, PermExit1P3.NumericM W.actualW.{u} n :=
  ⟨N_T_spec.1.trans (le_max_left ..),fun m hm =>
    (Classical.choose_spec (PermExit1P3.eventuallyM W.actualW.{u})).2 m (max_le_iff.mp hm).2⟩

theorem N_W_spec : 3 ≤ N_W.{u} ∧ ∀ n ≥ N_W.{u}, PermExit1P3.NumericM W.actualW.{u} n := N_M_spec

theorem Main_M (hn : N_M.{u} ≤ n) :
    RankEq K n := by
  have num := N_M_spec.2 n hn
  have n3 := num.1
  refine ⟨glynn_upper K n (by omega),fun m T ht => ?_⟩
  have b := W.allLengths T.L (max_le_iff.mp hn).1 num ht
  rwa [Fintype.card_fin] at b

theorem Main_T (ι : Type v) [Fintype ι] (L : ι → Parent K n)
    (hn : N_T.{u} ≤ n) (cov : T0 L (T_degree n hn)) :
    G n ≤ Fintype.card ι ∧ (Fintype.card ι = G n →
      (∀ i, term (L i) ≠ 0) ∧ Complete L univ ∧ Delta L = n-1 ∧ delta L = n-1) :=
  covered K n ι L hn cov

theorem Main_W (ι : Type v) [Fintype ι] (w : ι → K) (L : ι → Parent K n)
    (hn : N_W.{u} ≤ n) (len : Fintype.card ι = G n) (ht : TrueTable w L) :
    ∃ c : LineData L univ, Function.Bijective c.s ∧ ∀ i : (univ : Finset ι),
      (G n : K) * (∏ a, (c.d a : K)) * w i * (c.ρ i : K) = ∏ a, rowSign K (c.s i) a :=
  by
    obtain ⟨o⟩ := W.ordered L (N_W_spec.2 n hn) (max_le_iff.mp hn).1 len ht
    exact W.finish L o

end Perm86.TopLevel
