module

public import PermExit1P2.LexBand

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

def bias (v : Cursor K n s) (j : ℕ) (i : Fin n) :=
  dim (piece (v.pieces j) i true) - ((v.occupation+j:ℝ)/v.m)*dim (v.pieces j)

theorem extras (a : Supported v.R v.hits (v.pieces d)) (hh : v.hits.card ≤ s)
    (pm : 0 < v.m) (e : v.R ∪ r.toFinset=univ) :
    ∑ i ∈ v.Rᶜ, extra r (v.pieces d) i = ∑ i ∈ v.Rᶜ, bias v d i := by
  let Y := v.pieces d
  have g : ∑ i ∈ v.Rᶜ, incidence r Y i =
      ((v.occupation:ℝ)+d)*dim Y := by
    rw [← mass r a e]
    unfold incidence
    rw [sum_comm,Swap.volume,mul_sum]
    refine sum_congr rfl fun S hs => ?_
    by_cases z : lead r Y S
    · have h := card_sdiff_add_card_inter S v.R
      rw [leadSupport z a,Swap.memAll.mp hs] at h
      have u : (v.Rᶜ.filter (· ∈ S)).card = v.occupation+d := by
        rw [show v.Rᶜ.filter (· ∈ S) = S \ v.R by ext;simp [and_comm]]
        unfold Cursor.occupation
        omega
      rw [← sum_filter,sum_const,nsmul_eq_mul,u,Nat.cast_add]
    unfold Y at z ⊢
    simp [markZero z]
  unfold extra bias
  rw [sum_sub_distrib,sum_sub_distrib,g,sum_const,nsmul_eq_mul,
    show v.Rᶜ.card=v.m by rw [card_compl,Fintype.card_fin];rfl]
  have u : (0:ℝ)<v.m := by exact_mod_cast pm
  unfold Y
  field_simp

theorem biasCap (v : Cursor K n s) (j : ℕ) (lo : 0 < v.occupation)
    (hi : v.occupation+j < v.m) (i : Fin n)
    {x : ℝ} (hx : 0 ≤ x) (hd : v.delta i j ≤ x) :
    bias v j i ≤ v.m.choose (v.occupation+j)*x := by
  let k := v.occupation+j
  let θ := (k:ℝ)/v.m
  let C := (v.m.choose k:ℝ)
  have pm : (0:ℝ)<v.m := by exact_mod_cast (show 0<v.m by omega)
  have cp : 0 < C := by unfold C k;exact_mod_cast Nat.choose_pos hi.le
  have hp : 0 ≤ θ := by unfold θ;positivity
  have hu : θ ≤ 1 := (div_le_one pm).mpr (by exact_mod_cast hi.le)
  have z := splitWeight v.m k (by unfold k;omega) hi (dim (piece (v.pieces j) i true)) 0
  simp only [mixMean,zero_div,mul_zero,add_zero] at z
  have f := v.weighted i j lo hi
  unfold localGap mixMean at f
  have h : bias v j i / C = θ*(1-θ)*v.delta i j := by
    unfold bias
    rw [← Nat.cast_add,sub_div,mul_div_assoc,← z]
    change θ*v.present i j - θ*v.level j = θ*(1-θ)*(v.present i j-v.absent i j)
    rw [← f,← Nat.cast_add]
    unfold θ k
    ring
  have q := mul_le_mul_of_nonneg_left hd (mul_nonneg hp (sub_nonneg.mpr hu))
  have w := q.trans (mul_le_of_le_one_left hx (show θ*(1-θ) ≤ 1 by nlinarith))
  exact (div_le_iff₀ cp).mp (h.trans_le w) |>.trans_eq (mul_comm _ _)

theorem nextCap (h : Valid X R v) (p : Room n s a) (ht : R.card ≤ depth n a) :
    (v.m.choose (v.occupation+1):ℝ) ≤ 3*v.m.choose v.occupation := by
  obtain ⟨_,_,up,o,_⟩ := h.room p ht
  have g := chooseStepReal (show v.occupation ≤ v.m by omega)
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<v.occupation+1)
  rw [g,mul_comm (3:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

