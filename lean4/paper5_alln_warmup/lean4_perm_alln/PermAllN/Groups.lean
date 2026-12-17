module
public import PermAllN.Scale

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Block
variable {K : Type*} [Field K] {n : ℕ}

def fiber {I : Type*} [DecidableEq I] (g : Fin n → I) (i : I) : SetN n :=
  univ.filter fun t => g t = i

theorem fiber_part {I : Type*} [DecidableEq I] [Fintype I] (g : Fin n → I) (S : SetN n) :
    ∑ i, (fiber g i ∩ S).card = S.card := by
  rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (s := S) (by simp)]
  apply sum_congr rfl
  intro i _
  congr 1
  ext
  simp [fiber,and_comm]

theorem group_read {I : Type*} [DecidableEq I] [Fintype I] (g : Fin n → I) :
    assemble (fun i j => if g i = g j then 1 else 0 : Fin n → Fin n → K) =
    Q (fiber g) K := by
  have hv (a : I) : vec K (fiber g a) = ∑ i, if g i = a then unit K {i} else 0 :=
    sum_filter _ _
  have hs (a : I) :
      sqMul (vec K (fiber g a)) (vec K (fiber g a)) =
        ∑ i, ∑ j, if g i = a ∧ g j = a then sqMul (unit K {i}) (unit K {j}) else 0 := by
    rw [hv]
    simp only [map_sum,LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hi : g i = a <;> by_cases hj : g j = a <;> simp [hi,hj,sqMul_comm]
  unfold Q
  simp_rw [hs]
  rw [sum_comm]
  unfold assemble
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp [ite_and,ite_smul,eq_comm]

abbrev Picks (n : ℕ) := Fin n → Option (Fin n)

def label (s : Picks n) (e : Cell n) : Option (Fin n) :=
  if s e.1 = some e.2 then none else some e.1

theorem pick_row (p : Fin n → Cell n) (r : Fin n) :
    ∃ a : Option (Fin n), (univ.filter fun t => (p t).1 = r ∧ a ≠ some (p t).2).card % 2 = 0 := by
  let R := univ.filter fun t => (p t).1 = r
  by_cases h : R.card % 2 = 0
  · exact ⟨none, by simpa [R] using h⟩
  have ho : ∃ j : Fin n, (R.filter fun t => (p t).2 = j).card % 2 ≠ 0 := by
    by_contra! hn
    apply h
    rw [card_eq_sum_card_fiberwise (f := fun t => (p t).2) (t := univ) (s := R) (by simp)]
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_sum fun j _ => Nat.dvd_of_mod_eq_zero (hn j)
  obtain ⟨j,hj⟩ := ho
  refine ⟨some j,?_⟩
  have he : (univ.filter fun t => (p t).1 = r ∧ some j ≠ some (p t).2) =
      R.filter fun t => ¬ (p t).2 = j := by ext; simp [R,eq_comm]
  rw [he]
  have := card_filter_add_card_filter_not (s := R) (fun t => (p t).2 = j)
  omega

/-- All extracted cells may be collected in one block. -/
theorem picks_exist (p : Fin n → Cell n) :
    ∃ s : Picks n, ∀ a, a ≠ none → (fiber (label s ∘ p) a).card % 2 = 0 := by
  choose s hs using pick_row p
  refine ⟨s,?_⟩
  rintro (_ | r) h
  · contradiction
  have he : fiber (label s ∘ p) (some r) =
      univ.filter fun t => (p t).1 = r ∧ s r ≠ some (p t).2 := by
    ext t
    by_cases ht : (p t).1 = r <;> simp [fiber,label,ht,ite_eq_iff]
  rw [he]
  exact hs r

end PermAllN
