module

public import PermExit1.F2

set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

def FullAt (P : Parent K n) (hn : 2 ≤ n) : Prop :=
  LinearIndependent K P ∧ J_i P hn = ⊤

def Full (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) : Prop :=
  ∀ i ∈ D, FullAt (L i) (by omega)

def Z (L : ι → Parent K n) (D : Finset ι) (j : ℕ) (hj : j ≤ n) :=
  ⨆ i ∈ D, range (polarMap (term (L i)) j hj)

def Pspace (K : Type u) [Field K] (n j : ℕ) (hj : j ≤ n) :=
  range (polarMap (target K n) j hj)

def Span (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) : Prop :=
  Z L D 1 (by omega) = ⊤

def Same (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) : Prop :=
  ∀ i ∈ D, ∀ k ∈ D, ∀ Q ∈ J_phys K n (by omega),
    act Q.val (term (L i)).val = 0 ↔ act Q.val (term (L k)).val = 0

def prior {D : Finset ι} (π : Fin D.card ≃ ↥D) (t : Fin D.card) : Finset ι := by
  classical
  exact (univ.filter (· < t)).image fun x => (π x).val

def vInc (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :=
  finrank K (Vij (ordinary L n2) E i j hj)

def bInc (L : ι → Parent K n) (n2 : 2 ≤ n) (E : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n) :=
  finrank K (Nij (ordinary L n2) E i j hj)

def First (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι) (j : ℕ) (hj : j+2 ≤ n) : Prop :=
  ∀ (π : Fin D.card ≃ ↥D) (t : Fin D.card),
    n.choose j * bInc L (by omega) (prior π t) (π t) (j+2) hj =
    n.choose (j+2) * vInc L (by omega) (prior π t) (π t) j (by omega)

structure LineData (L : ι → Parent K n) (D : Finset ι) where
  o : Bool
  d : Fin n → Kˣ
  s : D → SigmaN n
  ρ : D → Kˣ
  π : D → Equiv.Perm (Fin n)
  u : D → Fin n → Kˣ
  eq : ∀ i : D, term (L i) = (ρ i : K) • signTerm (s i) d o
  slots : ∀ (i : D) j, linear K n (L i (π i j)) =
    (u i j : K) • linear K n (signParent (s i) d o j)
  scale : ∀ i, ∏ j, u i j = ρ i

def Line (L : ι → Parent K n) (D : Finset ι) : Prop := Nonempty (LineData L D)

def Complete (L : ι → Parent K n) (D : Finset ι) : Prop :=
  ∃ c : LineData L D, Function.Bijective c.s

def pos (o : Bool) (a j : Fin n) : Cell n := if o then (j,a) else (a,j)

@[simp] theorem sign_entry (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) (a j k : Fin n) :
    signParent s d o j (pos o a k) =
      if k = j then (d a : K) * rowSign K s a else 0 := by
  cases o <;> rfl

theorem sign_ne (K : Type u) [Field K] (s : SigmaN n) (a : Fin n) :
    rowSign K s a ≠ 0 := by unfold rowSign; split <;> simp

theorem linear_substitute (c : Cell n → K) (p : Cell n) (V : Poly K n) :
    aeval (fun g => X g - if g = p then V else 0) (linear K n c).val =
      (linear K n c).val - c p • V := by
  simp [linear_apply, smul_sub, sum_sub_distrib, smul_ite]

theorem match_factor (P Q : Parent K n) (r : K) (nz : ∀ t, P t ≠ 0)
    (h : term P = r • term Q) (j : Fin n) (p : Cell n) (hp : Q j p ≠ 0) :
    ∃ t, ∃ u : Kˣ, P t = (u : K) • Q j := by
  let V := (Q j p)⁻¹ • (linear K n (Q j)).val
  let e := aeval (R := K) (fun g : Cell n => X g - if g = p then V else 0)
  have hz : e (linear K n (Q j)).val = 0 := by
    rw [show e _ = _ from linear_substitute (Q j) p V]
    simp [V, smul_inv_smul₀ hp]
  have hq : e (term Q).val = 0 := by
    rw [term_apply, map_prod]
    exact prod_eq_zero (mem_univ j) hz
  have he : e (term P).val = 0 := by rw [h, Submodule.coe_smul_of_tower, map_smul, hq, smul_zero]
  rw [term_apply, map_prod, prod_eq_zero_iff] at he
  obtain ⟨t, _, ht⟩ := he
  have hc := (sub_eq_zero.mp ((linear_substitute (P t) p V).symm.trans ht))
  unfold V at hc
  rw [smul_smul] at hc
  let a := P t p * (Q j p)⁻¹
  have ha : P t = a • Q j := by
    apply (linear K n).injective
    rw [map_smul]
    exact Subtype.ext hc
  have hne : a ≠ 0 := fun h0 => nz t (by rw [ha,h0,zero_smul])
  exact ⟨t, Units.mk0 a hne, ha⟩

theorem slot_match (P : Parent K n) (hn : 0 < n) (nz : ∀ t, P t ≠ 0)
    (s : SigmaN n) (d : Fin n → Kˣ) (o : Bool) (r : Kˣ)
    (h : term P = (r : K) • signTerm s d o) :
    ∃ π : Equiv.Perm (Fin n), ∃ u : Fin n → Kˣ,
      (∀ j, linear K n (P (π j)) = (u j : K) • linear K n (signParent s d o j)) ∧
      ∏ j, u j = r := by
  let z : Fin n := ⟨0,hn⟩
  have hq (j : Fin n) : signParent s d o j (pos o z j) ≠ 0 := by simp [sign_ne]
  choose f u hu using fun j => match_factor P (signParent s d o) r nz h j _ (hq j)
  have inj : Function.Injective f := by
    intro j k hj
    by_contra ne
    have he := congrFun ((hu j).symm.trans ((congrArg P hj).trans (hu k))) (pos o z j)
    simp [ne, sign_ne] at he
  let π := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have hs (j) : linear K n (P (π j)) = (u j : K) • linear K n (signParent s d o j) := by
    rw [show π j = f j from rfl, hu, map_smul]
  refine ⟨π, u, hs, Units.ext ?_⟩
  have he := congrArg Subtype.val h
  rw [term_apply, ← Equiv.prod_comp π (fun j => (linear K n (P j)).val)] at he
  simp only [hs, Submodule.coe_smul_of_tower, Finset.prod_smul] at he
  have hne : (signTerm s d o).val ≠ 0 := by
    intro heq
    apply (show signTerm s d o ≠ 0 from ?_) (Subtype.ext heq)
    exact (nonzeroProduct _).mpr fun j hj => hq j (by rw [hj]; rfl)
  change (Units.coeHom K) (∏ j, u j) = _
  rw [map_prod]
  exact smul_left_injective K hne he

theorem uniqueSlots (L : ι → Parent K n) (n3 : 3 ≤ n) (nz : ∀ i t, L i t ≠ 0)
    (D : Finset ι) (o : Bool) (d : Fin n → Kˣ) (s : D → SigmaN n) (ρ : D → Kˣ)
    (eq : ∀ i : D, term (L i) = (ρ i : K) • signTerm (s i) d o) :
    ∃ c : LineData L D, (c.o,c.d,c.s,c.ρ) = (o,d,s,ρ) := by
  choose π u hs using fun i : D => slot_match (L i) (by omega) (nz i) (s i) d o (ρ i) (eq i)
  exact ⟨⟨o,d,s,ρ,π,u,eq,fun i => (hs i).1,fun i => (hs i).2⟩,rfl⟩

end PermExit1.F4_0
