import PSlotExamplesA
import PPassagePosition

/-! The first ordinary arrow in the four-slot example. -/
noncomputable section
namespace Paper1.SlotExamples
open PermExit1 PermExit1.F4_0 Module LinearMap

universe u v
variable {K : Type u} [Field K] [CharZero K] {n : ℕ} {ι : Type v}

/-- At the first position all input operators are available. In degree
two the permanent annihilators already reach the entire true quotient. -/
theorem first_full (L : ι → Parent K n) (i : ι) (hn : 2 ≤ n) (h : FullAt (L i) hn) :
    vInc L hn ∅ i 0 (by omega) = 1 ∧ bInc L hn ∅ i 2 hn = n.choose 2 := by
  have empty (j : ℕ) (hj : j ≤ n) : IF L ∅ j hj = ⊤ := by simp [IF]
  constructor
  · rw [vInc,Vij,ordinary_ker]
    change finrank K (range ((read (L i) 0 (by omega)).domRestrict (IF L ∅ 0 (by omega)))) = 1
    rw [empty,range_domRestrict,Submodule.map_top,range_eq_top.mpr (read_surj _ _ _),finrank_top]
    exact (full_rank h.1 0 (by omega)).trans (Nat.choose_zero_right n)
  · rw [bInc,Nij,ordinary_ker]
    change finrank K (range ((read (L i) 2 hn).domRestrict (IF L ∅ 2 hn ⊓ IP K n 2 hn))) = _
    rw [empty,top_inf_eq,range_domRestrict,full_read hn h,finrank_top]
    exact full_rank h.1 2 hn

def singleSign (s : SigmaN 4) (d : Fin 4 → Kˣ) (_ : Unit) : Parent K 4 :=
  signParent s d false

theorem sign_zero_drop (s : SigmaN 4) (d : Fin 4 → Kˣ) :
    vInc (singleSign s d) (by decide) ∅ () 0 (by decide) = 1 ∧
    bInc (singleSign s d) (by decide) ∅ () 2 (by decide) = 6 ∧
    Passage.g (singleSign s d) (by decide) ∅ () 0 = 0 := by
  obtain ⟨hv,hb⟩ := first_full (singleSign s d) () (by decide) (sign_full s d).1
  change bInc (singleSign s d) (by decide) ∅ () 2 (by decide) = 6 at hb
  refine ⟨hv,hb,?_⟩
  unfold Passage.g Passage.v Passage.b
  norm_num [hv,hb,Nat.choose]

end Paper1.SlotExamples
