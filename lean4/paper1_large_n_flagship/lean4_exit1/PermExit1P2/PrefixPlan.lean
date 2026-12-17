module

public import PermExit1P2.PrefixCut

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

variable {src : P2NumericInterface}

open Filter

theorem prefixUniform {b : ℕ} {c : ℝ} (hb : 3 ≤ b) (hc : c=1/32 ∨ c=sam)
    (c₃ c₅ : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ q : PrefixScale n b c, q.drift = driftStar b c₃ c₅ := by
  obtain ⟨hp,hu⟩ : 0 < c ∧ c ≤ 1 := by
    rcases hc with h|h
    · rw [h];norm_num
    rw [h]
    constructor <;> linarith [samHalfRange.1,samHalfRange.2]
  obtain ⟨lo,_,_,N,d⟩ := sharedDiscountStart b c₃ c₅ 0
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop N,prefixEventually b hp]
    with n hn h w
  obtain ⟨a,f,_⟩ := halfLarge w hp
  have v : 1 < power n 19 20 := Real.one_lt_rpow (by exact_mod_cast (show 1<n by omega))
    (by norm_num)
  have ht := Nat.ceil_lt_add_one (by linarith : 0 ≤ power n 19 20)
  have p : 0 < driftStar b c₃ c₅ := lt_of_lt_of_le (by
    have g : (3:ℝ) ≤ b := by exact_mod_cast hb
    linarith) lo
  refine ⟨⟨⟨hb,hc⟩,⟨a,f⟩,⟨by linarith,by linarith⟩,fun _ _ r => prefixAdjacent w hp hu hb r,
    fun m hm _ => prefixRepin w hp hu (by omega) m hm,?_,
    fun u h m _ l => prefixCut w hp hu u h m l,_,p,(d n h).1⟩,rfl⟩
  intro m u r L hl hL
  exact (Ratio.wideRoom (prefixWide w hu L (by omega)) hl r).2.2.2.2.2.2.2

