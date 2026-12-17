module

public import PermExit1.F4Recover

set_option maxHeartbeats 420000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem pair_act (F : Poly K n) (g h : Cell n) :
    act (cellPair K g h).val F = pderiv h (pderiv g F) := by
  change act (X g * X h) F = _
  rw [mul_comm,act_mul,act_X,act_X]

theorem legal_transfer (o : Bool) (d : Fin n → Kˣ) (F : Poly K n)
    (h : ∀ Q : Op K n 2, (∀ G : Poly K n, Legal o d G → act Q.val G = 0) → act Q.val F = 0) :
    Legal o d F := by
  refine ⟨fun j a b => ?_,fun j k jk a b => ?_,fun j k jk a b => ?_⟩
  · rw [← pair_act]
    exact h _ fun G hg => by rw [pair_act];exact hg.1 _ _ _
  · have he (G : Poly K n) : act (cellPair K (pos o a j) (pos o b k) -
        cellPair K (pos o b j) (pos o a k)).val G = 0 ↔
        pderiv (pos o b k) (pderiv (pos o a j) G) =
        pderiv (pos o a k) (pderiv (pos o b j) G) := by
      rw [Submodule.coe_sub,map_sub,LinearMap.sub_apply,pair_act,pair_act,sub_eq_zero]
    exact (he F).mp (h _ fun G hg => (he G).mpr (hg.2.1 j k jk a b))
  · have he (G : Poly K n) : act (((d b : K)^2) • cellPair K (pos o a j) (pos o a k) -
        ((d a : K)^2) • cellPair K (pos o b j) (pos o b k)).val G = 0 ↔
        ((d b : K)^2) • pderiv (pos o a k) (pderiv (pos o a j) G) =
        ((d a : K)^2) • pderiv (pos o b k) (pderiv (pos o b j) G) := by
      simp only [Submodule.coe_sub,Submodule.coe_smul_of_tower,map_sub,map_smul,
        LinearMap.sub_apply,LinearMap.smul_apply,pair_act,sub_eq_zero]
    exact (he F).mp (h _ fun G hg => (he G).mpr (hg.2.2 j k jk a b))

theorem recovered [CharZero K] (P : Parent K n) (n3 : 3 ≤ n) (nz : ∀ t, P t ≠ 0)
    (o : Bool) (d : Fin n → Kˣ) (kill : Legal o d (term P).val) :
    ∃ s : SigmaN n, ∃ π : Equiv.Perm (Fin n), ∃ u : Fin n → Kˣ,
      ∀ j, linear K n (P (π j)) = (u j : K) • linear K n (signParent s d o j) := by
  obtain ⟨π,hπ⟩ := column_slots P nz o kill.1
  obtain ⟨s,u,h⟩ := sign_vector _ d n3 (column_entry o P nz hπ) (read_pairs P nz o hπ d kill)
  refine ⟨s,π,u,fun j => ?_⟩
  rw [← map_smul]
  congr 1
  funext g
  obtain ⟨a,k,rfl⟩ := pos_surj o g
  by_cases he : j = k
  · subst k;simpa using h j a
  · simp [hπ j k he a,Ne.symm he]

theorem assemble (L : ι → Parent K n) (D : Finset ι) (o : Bool) (d : Fin n → Kˣ)
    (lines : ∀ i : D, ∃ s : SigmaN n, ∃ π : Equiv.Perm (Fin n), ∃ u : Fin n → Kˣ,
      ∀ j, linear K n (L i (π j)) = (u j : K) • linear K n (signParent s d o j)) :
    Line L D := by
  choose s π u hu using lines
  refine ⟨⟨o,d,s,fun i => ∏ j,u i j,π,u,?_,hu,fun _ => rfl⟩⟩
  intro i
  apply Subtype.ext
  rw [term_apply,← Equiv.prod_comp (π i) (fun j => (linear K n (L i j)).val)]
  simp only [hu,Submodule.coe_smul_of_tower,prod_smul]
  change _ = (Units.coeHom K) (∏ j, u i j) • _
  rw [map_prod]
  rfl

theorem line_propagation [CharZero K] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (nz : ∀ i t, L i t ≠ 0) (D E : Finset ι) (line : Line L D)
    (pass : ∀ Q : Op K n 2, (∀ i ∈ D, act Q.val (term (L i)).val = 0) →
      ∀ i ∈ E, act Q.val (term (L i)).val = 0) : Line L E := by
  obtain ⟨c⟩ := line
  apply assemble L E c.o c.d
  intro i
  apply recovered _ n3 (nz i)
  apply legal_transfer
  intro Q hQ
  apply pass Q _ _ i.property
  intro k hk
  rw [show term (L k) = _ from c.eq ⟨k,hk⟩,Submodule.coe_smul_of_tower,map_smul,
    hQ _ (sign_legal _ _ _),smul_zero]

end PermExit1.F4_0

namespace PermExit1.F4_T.T
open PermExit1.F4_0 Finset
variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {ι : Type*}

theorem columnDegree (P : Parent K n) (n3 : 3 ≤ n) (nz : ∀ t, P t ≠ 0)
    (o : Bool) (kill : Legal o 1 (term P).val) :
    ∃ s : SigmaN n, ∃ π : Equiv.Perm (Fin n), ∃ u : Fin n → Kˣ,
      ∀ j, linear K n (P (π j)) = (u j : K) • linear K n (signParent s 1 o j) :=
  recovered P n3 nz o 1 kill

theorem allLines [Fintype ι] (L : ι → Parent K n) (n3 : 3 ≤ n)
    (nz : ∀ i t, L i t ≠ 0) (D : Finset ι) (p s : ℕ) (hs : 2 ≤ s ∧ s ≤ p ∧ p < n)
    (hit : loss L (by omega) D p (by omega) = 0)
    (eq : kRank L (by omega) univ s (by omega) = kRank L (by omega) D s (by omega))
    (line : Line L D) : Line L univ := by
  have hn : 2 ≤ n := by omega
  have hz := (loss_zero L hn D s (by omega)).mpr
    (descend_ann L D s (by omega) _ (by omega : p ≤ n) hs.2.1
      ((loss_zero L hn D _ _).mp hit))
  have he := (balanceRanks L hn D s (by omega)).2
  rw [hz,zero_add] at he
  exact line_propagation L n3 nz D univ line fun Q h i _ =>
    (start L n3 D s ⟨hs.1,by omega⟩ he eq).2 Q h i

end PermExit1.F4_T.T
