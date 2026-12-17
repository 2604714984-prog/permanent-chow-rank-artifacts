module
public import PermAllN.Wave93B.PhysicalRank

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open Clifford Sparse
set_option maxHeartbeats 1600000

variable {K I ι : Type*} [Field K] [CharZero K] [Fintype I]
    {w : I → K} {L : I → Parent K n}

theorem JA93_S [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (G : Pair K ι n) (e : Fin (Fintype.card ι) ≃ ι) (α β : Fin n → K)
    (h : TrueTable w L) (hl : ∀ i t, L i t ≠ 0)
    (P : Finset I) (hs : ∀ i ∈ P, TwoCells (L i)) (hn : 10≤n)
    {m l : ℕ} (he : m+l=n) (ha : l=m+1 ∨ l=m+2)
    (hk : kappa L P (matQ G e α β) m l ≤ bonus n) :
    n.choose m * (2^(n-1)+n.choose m) ≤ width L m + width L l := by
  have ht := support_transfer G e α β h hl P hs hn he ha
  have hq : targetCost n m ≤ (width L m:ℚ)+width L l := by linarith only [ht,hk]
  unfold targetCost C at hq
  exact_mod_cast hq

def exteriorQ (α β : Fin n → K) :=
  matQ (exteriorPair K n) (Fintype.equivFin (Box n)).symm α β

theorem JA93_S_prefix (α β : Fin n → K)
    (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ i t, L i t ≠ 0)
    (P : Finset I) (hs : ∀ i ∈ P, TwoCells (L i)) (hn : 10≤n)
    {m l : ℕ} (he : m+l=n) (ha : l=m+1 ∨ l=m+2)
    (hk : kappa L P (exteriorQ α β) m l ≤ bonus n) :
    2^(n-1) ≤ Fintype.card I := by
  have ht := JA93_S (exteriorPair K n) (Fintype.equivFin (Box n)).symm α β h hl P hs hn he ha hk
  have hu := ht.trans (complementary h hw he)
  rw [mul_add,← pow_two,mul_comm (n.choose m)] at hu
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_add_le_add_right hu) (Nat.choose_pos (by omega))

theorem JA93_S_AllN {m : ℕ} (hn : 10 ≤ n) (T : Table K n m)
    (h : TrueTable T.w T.L) (hs : ∀ i : Fin m, Live T i → TwoCells (T.L i)) :
    2^(n-1) ≤ m := by
  obtain ⟨ht,hw,hl,hm⟩ := reduced T h
  let k := (n-1)/2
  apply le_trans _ hm
  exact JA93_S_prefix (fun _ => 1) (fun _ => 1) ht hw hl univ
    (fun i _ => hs i ((active_iff T _).mp i.property)) hn
    (m:=k) (l:=n-k) (by unfold k;omega) (by unfold k;omega) (univ_kappa _ _ _ _)

theorem polynomial_two_cells_from_10 {m : ℕ} (hn : 10 ≤ n)
    (c : Fin m → K) (L : Fin m → Fin n → (Fin n × Fin n) → K)
    (h : (∑ a, c a • ∏ i, ∑ e, L a i e • MvPolynomial.X e :
        MvPolynomial (Fin n × Fin n) K) =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (i, σ i))
    (hs : ∀ a, c a ≠ 0 → (∀ i, L a i ≠ 0) → TwoCells (L a)) :
    2^(n-1) ≤ m := by
  refine JA93_S_AllN hn (⟨c,L⟩ : Table K n m) ?_ (fun i hi => hs i hi.1 hi.2)
  apply Subtype.ext
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,
    term_apply,linear_apply,target_apply]
  exact h


end PermAllN.Wave93B

