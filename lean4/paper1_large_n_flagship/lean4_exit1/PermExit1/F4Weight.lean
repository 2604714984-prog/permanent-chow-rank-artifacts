module

public import PermExit1.F4_0
public import PermExit1.F4Transform

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_Chi.Char
open Finset Module LinearMap PermExit1.F4_0
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem weight [CharZero K] (n3 : 3 ≤ n) (d : Fin n → Kˣ) (w : SigmaN n → K) (o : Bool) :
    (∑ s, w s • signTerm s d o = target K n) ↔
      ∀ s, (G n : K) * (∏ a, (d a : K)) * w s = ∏ a, rowSign K s a := by
  let D := ∏ a, (d a : K)
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (d i).ne_zero
  have hg : ∑ s : SigmaN n, signWeight K s • (signTerm s d o).val = D • (target K n).val := by
    have h := congrArg (twist (rotate o) (fun g => d g.1)) (glynn_sum K n (by omega))
    change twist _ _ (∑ s : SigmaN n, signWeight K s • base K s) = _ at h
    simpa only [map_sum,map_smul,twist_base,twist_target] using h
  have hc (s : SigmaN n) : D * w s = signWeight K s ↔
      (G n : K) * D * w s = ∏ a, rowSign K s a := by
    rw [signWeight,eq_div_iff (G_ne K n),mul_comm _ (G n : K),mul_assoc]
  rw [← Subtype.coe_inj, Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower]
  constructor
  · intro h
    have he : ∑ s, (D * w s - signWeight K s) • base K s = 0 := by
      apply (twist_inv (rotate o) (fun g => d g.1)).injective
      rw [map_sum,map_zero]
      simp only [map_smul,twist_base]
      simp only [sub_smul,mul_smul,sum_sub_distrib,
        ← Finset.smul_sum,h,hg,sub_self]
    exact fun s => (hc s).mp (sub_eq_zero.mp (base_free (by omega) _ he s))
  · intro h
    apply (smul_right_injective (Poly K n) hd)
    dsimp only
    rw [← hg, Finset.smul_sum]
    exact sum_congr rfl fun s _ => by rw [smul_smul,(hc s).mpr (h s)]

theorem law (K : Type u) [Field K] [CharZero K] (n : ℕ) : WeightLaw K n :=
  fun hn d w o => weight hn d w o

end PermExit1.F4_Chi.Char
