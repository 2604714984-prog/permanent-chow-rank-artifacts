module
public import PermAllN.Wave93B.LinearRise

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
set_option maxHeartbeats 1200000
open MvPolynomial Board
open scoped Pointwise
variable {K I : Type*} [Field K] {j : ℕ}

open Clifford
variable {L : I → Parent K n} {P : Finset I}

def reflectB (K : Type*) [Field K] (n : ℕ) : Module.End K (Box n → K) where
  toFun f B := f (opp B)
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

def residualIdeal (L : I → Parent K n) (P : Finset I) (j : ℕ) :=
  (chartSpace L P j (n-j)).map (reflectB K n)

def readQ (K : Type*) [Field K] (n j : ℕ) :=
  (reflectB K n).comp (coord K n j (n-j))

theorem read_degree {D : Op K n j} (hj : j≤n) {B : Box n}
    (he : readQ K n j D B ≠ 0) : OnLayer B j := by
  have h := coord_layer (show coord K n j (n-j) D (opp B) ≠ 0 from he)
  have := card_finset_fin_le B.1
  have := card_finset_fin_le B.2
  simp [OnLayer,opp,card_compl] at h
  unfold OnLayer;omega

theorem read_mem {D : Op K n j} (h : D ∈ vanishAt L P j) :
    readQ K n j D ∈ residualIdeal L P j := ⟨_,⟨D,h,rfl⟩,rfl⟩

theorem residual_dim [Fintype I] [CharZero K] {w : I → K} (h : TrueTable w L)
    (P : Finset I) (hj : j≤n) : finrank K (residualIdeal L P j) = residual L P j := by
  have hi : Function.Injective (reflectB K n) := by
    intro x y e
    funext B
    have he : x (opp (opp B)) = y (opp (opp B)) := congrFun e (opp B)
    rwa [opp_inv] at he
  rw [residualIdeal,dim_map hi,chart_dim h _ (Nat.add_sub_of_le hj)]

def atom (K : Type*) [Field K] (i k : Fin n) : Op K n 1 :=
  matchingOp (A:=({i},{k})) K ⟨card_singleton _,card_singleton _⟩

theorem read_atom [CharZero K] (hj : j<n) (D : Op K n j) (i k : Fin n) :
    readQ K n (j+1) (mulOp D (atom K i k)) = addCell i k (readQ K n j D) := by
  funext B
  let A : Box n := ({i},{k})
  have ha : OnLayer A 1 := ⟨card_singleton _,card_singleton _⟩
  have hid : apart A (opp B) ↔ i ∈ B.1 ∧ k ∈ B.2 := by simp [apart,A,opp]
  change coord K n (j+1) (n-(j+1)) (mulOp D (matchingOp K ha)) (opp B) = _
  unfold addCell
  split
  · rename_i h
    have he : ((opp B).1 ∪ A.1,(opp B).2 ∪ A.2) = opp (B.1.erase i,B.2.erase k) := by
      ext <;> simp [opp,A]
    by_cases hb : OnLayer (opp B) (n-(j+1))
    · rw [combine D ha hb (hid.mpr h) (show n-(j+1)+1=n-j by omega),he]
      rfl
    have h' : ¬ OnLayer (opp (B.1.erase i,B.2.erase k)) (n-j) := by
      rw [← he]
      have hd := hid.mpr h
      simp only [OnLayer,card_union_of_disjoint hd.1.symm,card_union_of_disjoint hd.2.symm,
        ha.1,ha.2]
      unfold OnLayer at hb;omega
    have hv : ∀ {p q} {u : Op K n p} {T : Box n}, ¬ OnLayer T q → coord K n p q u T = 0 :=
      fun h => Classical.byContradiction fun he => h (coord_layer he)
    rw [hv hb]
    exact (hv h').symm
  rename_i h
  exact Classical.byContradiction fun he => h (hid.mp (separate D ha (coord_layer he) he))

theorem actual_ideal [CharZero K] (L : I → Parent K n) (P : Finset I) :
    BoardIdeal (residualIdeal L P) := by
  constructor
  · rintro j hj _ ⟨_,⟨D,_,rfl⟩,rfl⟩ T he
    exact read_degree (D:=D) hj he
  rintro j hj _ ⟨_,⟨D,hD,rfl⟩,rfl⟩ i k
  rw [show reflectB K n (coord K n j (n-j) D) = readQ K n j D by rfl,← read_atom hj]
  exact read_mem (survives hD _)

end Sparse

end PermAllN.Wave93B
