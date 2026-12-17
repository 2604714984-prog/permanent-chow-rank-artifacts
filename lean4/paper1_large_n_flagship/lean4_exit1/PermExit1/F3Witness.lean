module

public import PermExit1.F3Propagation

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset MvPolynomial

variable {K : Type*} [Field K] [CharZero K] {n p ℓ : ℕ}

theorem nonzeroWitness (P : Parent K n) (n2 : 2 ≤ n) (miss : ¬FullAt P n2)
    (hp5 : 5 ≤ p ∧ p+5 ≤ n) (big : 100 * finrank K (Phi P p (by omega)) > 99 * n.choose p)
    (short : ∀ g ∈ ({1,2,3} : Finset ℕ), 100 * (n-g).choose (p-1) > n.choose p) :
    ∃ e ∈ ({3,5} : Finset ℕ), ∃ h : e+2 ≤ n, ∃ z : Op K n e,
      slotMap P z.val ≠ 0 ∧ annihilates P n2 e h z := by
  by_cases noW1 : noAxisCube P
  · have split : (∃ I J, slotMap P (det3 K false I J) ≠ 0) ∨
        (∃ o u v a c b, slotMap P ((minorTwo K o u v a c)^2 * X (orient o u b)) ≠ 0) := by
      by_cases ind : LinearIndependent K P
      · exact rectOrThird P n2 (by omega) (independentFull ind _) (fun h ↦ miss ⟨ind,h⟩) noW1
      obtain ⟨A,m,hA⟩ := shortestRel ind
      have size : 4 ≤ A.card := by
        by_contra! small
        have hm := short A.card (by simp;omega)
        obtain ⟨t,ht⟩ := card_pos.mp hA
        obtain ⟨c,hc,z⟩ := m.1
        have b := shortLoss (L := P) (A := A) (p := p) (by omega) (by omega)
          ⟨c,⟨t,ht,hc t ht⟩,z⟩
        omega
      obtain ⟨edges,_,_,hn⟩ := threeEdges P n2 A m size noW1
      exact Or.inl ⟨_,_,hn⟩
    rcases split with ⟨I,J,h⟩ | ⟨o,u,v,a,c,b,h⟩
    · exact ⟨3,by simp,by omega,⟨_,detDegree I J⟩,h,byDet P n2 (by omega) I J⟩
    · let q := (minorTwo K o u v a c)^2 * X (orient o u b)
      have hq : q.IsHomogeneous 5 :=
        ((minorDegree o u v a c).pow 2).mul (isHomogeneous_X K _)
      refine ⟨5,by simp,by omega,⟨q,hq⟩,h,byAxis P n2 _ (by decide) _ ?_⟩
      exact fun f hf ↦ (W3_all P n2 o u v a c b f hf).2.1 (by omega)
  · unfold noAxisCube at noW1
    push Not at noW1
    obtain ⟨a,b,ab,hn⟩ := noW1
    have hg : (X a ^ 2 * X b : Poly K n).IsHomogeneous 3 :=
      ((isHomogeneous_X K a).pow 2).mul (isHomogeneous_X K b)
    refine ⟨3,by simp,by omega,⟨_,hg⟩,hn,byAxis P n2 _ (by decide) _ ?_⟩
    exact fun f hf ↦ (W1_all P n2 a b ab f hf).2.1 (by omega)

/-- A single subspace and one dimension estimate for all kernel directions.
    The argument works at every position satisfying the displayed bounds. -/
theorem witness {ι : Type*} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
    {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n} {a : EvalFamily L n2}
    (B : HighData L n2 p ℓ hp he a) (i : ι) (_hi : i ∈ B.high)
    (miss : ¬FullAt (L i) n2) (big : 100 * finrank K (Phi (L i) p (by omega)) > 99 * n.choose p)
    (hp5 : 5 ≤ p ∧ p+5 ≤ n)
    (short : ∀ g ∈ ({1,2,3} : Finset ℕ), 100 * (n-g).choose (p-1) > n.choose p)
    (prod : ∀ e ∈ ({3,5} : Finset ℕ), 100 * (n-e).choose p ≥ 2 * n.choose p) :
    ∃ U : Submodule K (Phi (L i) p (by omega)), n.choose p ≤ 100 * n^5 * finrank K U ∧
      ∀ u ∈ U, ∀ f, phi (L i) 1 (by omega) f = 0 →
        ∀ Q : J_phys K n n2, markedWord (L i) n2 (p+2) (by omega) f
          (quadPhi (L i) n2 p (by omega) Q u) = 0 := by
  obtain ⟨e,he',h,z,nz,hz⟩ := nonzeroWitness (L i) n2 miss hp5 big short
  have le : e ≤ 5 := by simp at he';omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show e ≤ p by omega)
  exact ⟨witnessSpace (L i) (e+d) (by omega) d z.val,
    witnessDim (by omega) (by omega) le z nz big (prod e he'),
    killsSpace (L i) n2 (by omega) z hz⟩

end PermExit1.F3
