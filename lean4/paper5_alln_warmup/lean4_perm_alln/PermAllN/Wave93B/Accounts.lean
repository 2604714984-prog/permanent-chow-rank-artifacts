module
public import PermAllN.Wave93B.ActualIdeal

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Sparse
open Clifford
set_option maxHeartbeats 1600000


structure Accounts (n : ℕ) (v c u r : ℕ → ℚ) : Prop where
  vnn : ∀ i, 0 ≤ v i
  cnn : ∀ i, 0 ≤ c i
  unn : ∀ i, 0 ≤ u i
  rnn : ∀ i, 0 ≤ r i
  mass : ∀ i, u i + c i = C n i ^ 2
  simple : ∀ i, c i ≤ v i
  cap : ∀ i≤n, (i.factorial:ℚ)*c i ≤ 2^i*v i
  rise : ∀ i, 2*i<n → v i ≤ v (i+1)
  jump : ∀ i, 2*i+2≤n → v i + c (i+2) ≤ v (i+2)
  zero : r 0 = 0
  hi : ∀ i≤n, (n:ℚ)^2 * r i ≤ (i:ℚ)^2 * u i
  lo : ∀ i<n, ((n:ℚ)-i)^2 * u i ≤ (n:ℚ)^2 * r (i+1)
  both : ∀ i<n, (2*(n:ℚ)-i)*r i ≤ i*(u i-r (i+1))

def earn (v u r : ℕ → ℚ) (i : ℕ) := v i + seq (fun j => u j-r j) i
def targetCost (n m : ℕ) := C n m * (2^(n-1)+C n m)

def bonus (n : ℕ) : ℚ := if n=10 then 13600 else if n=11 then 96449/4 else 0

variable {K I ι : Type*} [Field K] [Fintype I] [Fintype ι] [Nonempty ι] [CharZero K]
    {w : I → K} {L : I → Parent K n}

def maxR (G : Pair K ι n) (L : I → Parent K n) (P : Finset I) :=
  incoming fun j => peakK (axes G) (stack ι (residualIdeal L P j)) / (Fintype.card ι : ℚ)

omit [Fintype I] [CharZero K] [Nonempty ι] in
theorem maxR_ge (G : Pair K ι n) (L : I → Parent K n) (P : Finset I)
    (x y : Fin n → K) (j : ℕ) :
    rankJ G x y (residualIdeal L P) j ≤ maxR G L P j := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [rankJ,maxR,incoming,incoming]
    exact div_le_div_of_nonneg_right (peak_ge (D:=axes G) (blend_mem _ _) (blend_mem _ _) _)
      (by positivity)

include w in
theorem accounts (G : Pair K ι n) (h : TrueTable w L) (hl : ∀ i t, L i t ≠ 0)
    (P : Finset I) (hs : ∀ i ∈ P, TwoCells (L i)) (hn : 2≤n) :
    Accounts n (fun j => a L P j) (fun j => kept L P j) (fun j => residual L P j) (maxR G L P) := by
  classical
  let d : ℚ := Fintype.card ι
  have hd : 0<d := by unfold d;positivity
  let U := fun i => stack ι (residualIdeal L P i)
  let R := incoming fun j => peakK (axes G) (U j)
  have vu (i) (hi : i≤n) : sz (U i) = d * residual L P i := by
    rw [show U i = stack ι (residualIdeal L P i) from rfl,size_stack,sz,residual_dim h P hi]
  have vr (i) : R i = d * maxR G L P i := by
    cases i with
    | zero => simp [R,maxR,incoming]
    | succ i => exact (mul_div_cancel₀ _ hd.ne').symm
  have hh := on_ideal G (actual_ideal L P)
  have hp := profile hh
  constructor
  · intro i;positivity
  · intro i;positivity
  · intro i;positivity
  · intro i
    cases i with
    | zero => exact le_rfl
    | succ i => rw [maxR,incoming,peakK];positivity
  · intro i
    unfold C
    rw [add_comm]
    exact_mod_cast kept_sum h P i
  · intro i
    exact_mod_cast (show kept L P i ≤ a L P i from Nat.sub_le ..)
  · intro i hi
    exact_mod_cast subprod_cap h hs hi
  · intro i hi
    exact_mod_cast rise L hl P hi
  · intro i hi
    have ha := extension_pay hl (empty_subset P) i hi
    have hz : a L ∅ i = 0 := by
      have e := Submodule.finrank_le ((W L i).map (project (∅ : Finset I)))
      rw [ambient_dim,Fintype.card_coe,card_empty,zero_mul] at e
      exact Nat.eq_zero_of_le_zero e
    have he := (prefix_order L P (i+2)).1
    exact_mod_cast (show a L P i + kept L P (i+2) ≤ a L P (i+2) by unfold kept;omega)
  · rfl
  · intro i hi
    have he : R i ≤ Jd n i * fill n U i := hp.upper i hi
    have ht : (n:ℚ)^2 * (Jd n i * fill n U i) = (i:ℚ)^2 * (d * residual L P i) := by
      rw [← vu i hi,← fill_eq hi,Jd]
      have hn' : 0<n := by omega
      field_simp
    rw [vr] at he
    apply le_of_mul_le_mul_left _ hd
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℚ)),ht]
  · intro i hi
    have he : ((n:ℚ)-i)^2 * sz (U i) ≤ (n:ℚ)^2 * R (i+1) := floor_rank hh hi
    rw [vu _ hi.le,vr] at he
    apply le_of_mul_le_mul_left _ hd
    linarith only [he]
  intro i hi
  have e : (2*(n:ℚ)-i)*R i ≤ i*(C n i^2 * fill n U i - R (i+1)) := hp.joint i hi
  rw [fill_eq hi.le,vu _ hi.le,vr,vr] at e
  apply le_of_mul_le_mul_left _ hd
  linarith only [e]

end Sparse

end PermAllN.Wave93B
