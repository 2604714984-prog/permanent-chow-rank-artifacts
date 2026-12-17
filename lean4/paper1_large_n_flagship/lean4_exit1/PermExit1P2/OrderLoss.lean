module

public import PermExit1P2.OrderSlices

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

def costUnit (n : ℕ) (c : ℝ) := 32/(c^2*n)
def loss (L : Parent K n) (c : ℝ) (R : Flags n) := costUnit n c*totalMean L R (halfSample n c)

omit [CharZero K] in
theorem totalPos (L : Parent K n) (R : Flags n) (k : ℕ) : 0 ≤ totalMean L R k :=
  div_nonneg (sum_nonneg (fun _ _ => nullityNonneg _ _)) (by positivity)

omit [CharZero K] in
theorem lossPos (L : Parent K n) (c : ℝ) (R : Flags n) : 0 ≤ loss L c R :=
  mul_nonneg (by unfold costUnit;positivity) (totalPos _ _ _)

omit [CharZero K] in
theorem repinned (L : Parent K n) (p : PrefixScale n b c) (h : R.card ≤ horizon n)
    {q : ℕ} (hq : 0 < q) (hq' : q+1 ≤ halfSample n c) :
    defectMean L R q/q ≤ loss L c R ∧
    (∀ i ∉ R,defectMean L (insert i R) q/q ≤ loss L c R) ∧
    (zeroSites L R).card/(Rᶜ.card:ℝ) ≤ loss L c R := by
  let m := Rᶜ.card
  let M := halfSample n c
  let u := totalMean L R M
  have hm : m+R.card=n := by
    rw [show m = n-R.card by rw [show m = Rᶜ.card from rfl,card_compl,Fintype.card_fin]]
    exact Nat.sub_add_cancel (by simpa using card_le_univ R)
  obtain ⟨a,d,e,l⟩ := bound p
  have t : M ≤ m := by unfold M;omega
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have pM : (0:ℝ) < M := by exact_mod_cast (show 0 < M by unfold M;omega)
  have u₀ := totalPos L R M
  obtain ⟨i,j⟩ := max_le_iff.mp (p.repin m (by omega) (by omega))
  have f : u/M ≤ loss L c R := by
    simpa only [loss,costUnit,u,M,one_div,div_eq_inv_mul,mul_one] using mul_le_mul_of_nonneg_right i u₀
  obtain ⟨_,_,z,g,k⟩ := repin L R m M q hm hq hq' t
  refine ⟨z.trans f,fun i hi => (g i hi).trans ?_,le_trans ?_ f⟩
  · rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right j u₀
  · exact (div_le_div_iff₀ pm pM).mpr (by rw [mul_comm u];exact k)

theorem Regular.cap (a : Regular A R v) (j : ℕ) (hi : v.occupation+j ≤ v.m) :
    v.level j ∈ Set.Icc (0:ℝ) 1 := by
  let D := univ.filter (fun S : Word n (A.s+j) => S.val ∩ v.R = v.hits)
  have h : dim (v.pieces j) ≤ D.card := by
    apply supportDim
    intro y hy S hS
    by_contra e
    exact hS (mem_filter.mpr ⟨mem_univ _,(a.2.2 j).1 y hy S e⟩)
  have d : D.card ≤ (v.Rᶜ.powersetCard (v.occupation+j)).card := by
    apply card_le_card_of_injOn (fun S => S.val \ v.R)
    · intro S hS
      have g := card_sdiff_add_card_inter S.val v.R
      rw [(mem_filter.mp hS).2,S.property] at g
      exact mem_powersetCard.mpr ⟨fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2,
        by dsimp only;unfold Cursor.occupation;have := a.2.1;omega⟩
    · intro S hS T hT eq
      dsimp only at eq
      apply Subtype.ext
      have e : S.val ∩ v.R = T.val ∩ v.R :=
        (mem_filter.mp hS).2.trans (mem_filter.mp hT).2.symm
      ext i
      by_cases f : i ∈ v.R
      · simpa [f] using (show i ∈ S.val ∩ v.R ↔ i ∈ T.val ∩ v.R by rw [e])
      · simpa [f] using (show i ∈ S.val \ v.R ↔ i ∈ T.val \ v.R by rw [eq])
  rw [card_powersetCard,card_compl,Fintype.card_fin] at d
  have f := Nat.choose_pos hi
  exact ⟨by unfold Cursor.level dim;positivity,(div_le_one (by positivity :
    0 < (v.m.choose (v.occupation+j):ℝ))).mpr (h.trans (by exact_mod_cast d))⟩

