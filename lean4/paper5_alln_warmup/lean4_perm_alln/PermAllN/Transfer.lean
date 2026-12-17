module
public import PermAllN.Full
public import PermAllN.Minor

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Block
variable {K I : Type*} [Field K] [Fintype I] {n : ℕ}

/-- Each column counts ordered pairs of distinct slots within one block. -/
def countsMatrix (H : I → SetN n) (k : ℕ) : Matrix (SetN n) (PermExit1.Sub (Fin n) k) ℤ :=
  Matrix.of fun S T => ∑ a, ∑ i ∈ H a, if i ∈ S then
    ∑ j ∈ H a, if j ∈ S.erase i then
      (if (S.erase i).erase j = T.val then (1:ℤ) else 0) else 0 else 0

theorem countsMatrix_cast (K : Type*) [Field K] (H : I → SetN n) (k : ℕ)
    (S : SetN n) (T : PermExit1.Sub (Fin n) k) :
    testMap (Q H K) k (Pi.single T 1) S = (countsMatrix H k S T:K) := by
  let x := embedLayer (Pi.single T (1:K))
  have he (R : SetN n) : x R = if R = T.val then 1 else 0 := by
    by_cases h : R.card = k
    · simp [x,embedLayer_apply,h,Pi.single_apply,Subtype.ext_iff]
    have hn : R ≠ T.val := fun hh => h (hh ▸ T.property)
    rw [ite_eq_right hn]
    exact embedLayer_ne _ _ h
  change sqMul (Q H K) x S = _
  simp only [Q,map_sum,LinearMap.sum_apply,Finset.sum_apply,sqMul_assoc,
    countsMatrix,Matrix.of_apply,Int.cast_sum,apply_ite (Int.cast (R := K)),
    Int.cast_one,Int.cast_zero]
  apply sum_congr rfl
  intro a _
  change U K (H a) (U K (H a) x) S = _
  simp only [U_apply,he]

theorem squares_minor (H : I → SetN n) (o : I) (ev : ∀ i, i ≠ o → (H i).card % 2 = 0)
    (part : ∀ S : SetN n, ∑ i, (H i ∩ S).card = S.card)
    (k : ℕ) (hk : 2*k+2 ≤ n) :
    ∃ r : PermExit1.Sub (Fin n) k ↪ SetN n,
      ((countsMatrix H k).submatrix r _root_.id).det ≠ 0 := by
  classical
  have hi := squares_good_of_grid Grid.real_box H o ev part k hk
  obtain ⟨r,hr⟩ := rows_of_inj _ hi
  exact ⟨r,by exact_mod_cast (minor_iff _ r _ (countsMatrix_cast ℝ H k)).mp hr⟩

theorem squares_good [CharZero K] (H : I → SetN n) (o : I) (ev : ∀ i, i ≠ o → (H i).card % 2 = 0)
    (part : ∀ S : SetN n, ∑ i, (H i ∩ S).card = S.card) :
    Good (Q H K) := by
  classical
  intro k hk
  obtain ⟨r,hn⟩ := squares_minor H o ev part k hk
  have hi := (minor_iff (testMap (Q H K) k) r _ (countsMatrix_cast K H k)).mpr
    (by exact_mod_cast hn)
  exact fun x y e => hi (funext fun i => congrFun e (r i))

end PermAllN
