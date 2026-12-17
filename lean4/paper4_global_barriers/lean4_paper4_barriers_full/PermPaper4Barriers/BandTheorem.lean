module
public import PermPaper4Barriers.BandPhysical
public import PermPaper4Barriers.BandPolar
public import Mathlib.Basic.Real.Basic

open MvPolynomial Finset Matrix
noncomputable section
namespace PermPaper4Barriers.Band
@[expose] public section
variable {K A B : Type} [Field K] {n a : ℕ}

/-- Maximum rank on actual products over the ground field. -/
def splitRank [Fintype A] (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K) : ℕ :=
  sSup (Set.range fun z => (N (Grad.splitForm z)).rank)

theorem rank_bdd [Fintype A] (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K) :
    BddAbove (Set.range fun z => (N (Grad.splitForm z)).rank) := by
  refine ⟨Fintype.card A,?_⟩
  rintro _ ⟨z,rfl⟩
  exact rank_le_card_width _

theorem attained [Fintype A] (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K) :
    ∃ z, (N (Grad.splitForm z)).rank = splitRank N :=
  Nat.sSup_mem (Set.range_nonempty _) (rank_bdd N)

def readEntry (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K)
    (b : B) (a : A) : Module.Dual K (Grad.Forms (Cell n) K n) where
  toFun p := N p b a
  map_add' := by intros; simp
  map_smul' := by intros; simp

theorem products_zero {R : Type} [CommRing R] [Algebra K R] (V : Submodule K R)
    (L : R →ₗ[K] K) (h : ∀ f : Fin n → R, (∀ i, f i ∈ V) → L (∏ i, f i) = 0) :
    ∀ p ∈ V^n, L p = 0 := by
  induction n generalizing L with
  | zero =>
    intro p hp
    rw [pow_zero,Submodule.mem_one] at hp
    obtain ⟨t,rfl⟩ := hp
    have h1 : L 1 = 0 := by simpa using h (fun _ => 0) (fun _ => V.zero_mem)
    rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,smul_zero]
  | succ n ih =>
    intro p hp
    rw [pow_succ'] at hp
    refine Submodule.mul_induction_on (C := fun x => L x = 0) hp ?_ ?_
    · intro x hx y hy
      refine ih (L.comp (Algebra.lmul K R x)) ?_ y hy
      intro f hf
      have hh : ∀ i, (Fin.cons x f : Fin (n+1) → R) i ∈ V := by
        intro i
        cases i using Fin.cases with
        | zero => simpa using hx
        | succ i => simpa using hf i
      simpa [Fin.prod_univ_succ] using h _ hh
    · intro x y hx hy; rw [map_add,hx,hy,add_zero]

theorem splitRank_pos [Fintype A] [Fintype B] (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K)
    (hne : N ≠ 0) : 0 < splitRank N := by
  classical
  by_contra! h
  have hz (z : Slots n → K) : N (Grad.splitForm z) = 0 := by
    have hr : (N (Grad.splitForm z)).rank = 0 :=
      Nat.eq_zero_of_le_zero ((le_csSup (rank_bdd N) (Set.mem_range_self z)).trans h)
    rw [Matrix.rank,Submodule.finrank_eq_zero,LinearMap.range_eq_bot] at hr
    ext i j
    have e := LinearMap.congr_fun hr (Pi.single j 1)
    simpa [Matrix.mulVecLin_apply] using congrFun e i
  apply hne
  apply LinearMap.ext
  intro p
  ext b a
  let L := (readEntry N b a).comp (Cubic.project n)
  have hp : p.val ∈ (homogeneousSubmodule (Cell n) K 1)^n := by
    rw [homogeneousSubmodule_one_pow]; exact p.property
  have hL : L p.val = 0 := by
    refine products_zero _ L ?_ _ hp
    intro f hf
    choose v hv using fun i => Cubic.linear_repr _ (hf i)
    let z : Slots n → K := fun t => v t.1 t.2
    have he : (∏ i, f i) = (Grad.splitForm z).val := by
      change _ = ∏ i, Grad.linear (v i)
      simp only [hv]
    simp [he,L,Cubic.project_val,readEntry,hz]
  unfold L at hL
  rw [LinearMap.comp_apply,Cubic.project_val] at hL
  exact hL

def quotient [Fintype A] (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix B A K) : ℝ :=
  ((N (Grad.target K n)).rank : ℝ) / splitRank N

variable {S T : Type} {E : S → Type} {F : T → Type}
    (k : S → ℕ) (l : T → ℕ)
    (e : ∀ u, Grad.Forms (Cell n) K (k u) ≃ₗ[K] (E u → K))
    (f : ∀ v, Grad.Forms (Cell n) K (l v) ≃ₗ[K] (F v → K))
    (N : Grad.Forms (Cell n) K n →ₗ[K] Matrix (Σ v, F v) (Σ u, E u) K)
    (H : T → S → MvPolynomial (Cell n) K)

/-- Paper 4's pure-power symbol. Labels index individual auxiliary basis vectors.
No equivariance, choice of pivot, rank cost, or formula on general products is assumed. -/
structure Symbol (a : ℕ) : Prop where
  degree : ∀ v u, (H v u).IsHomogeneous (n-k u-l v)
  support : ∀ v u, H v u ≠ 0 → n ≤ k u + l v + a ∧ k u + l v ≤ n
  action : ∀ x u v (i : E u) (j : F v),
    N (powerForm n x) ⟨v,j⟩ ⟨u,i⟩ =
      e u (powerForm (k u) x) i * f v (powerForm (l v) x) j * eval x (H v u)

variable [CharZero K] (h : Symbol k l e f N H a)

def compressed (h : Symbol k l e f N H a) :
    Matrix (Face n l) (Face n k) (MvPolynomial (Slots n) K) :=
  Matrix.of fun i j => coupling (H i.1 j.1) (h.degree i.1 j.1) j.2 i.2

theorem compressed_band : Banded n a (fun j => k j.1) (fun i => l i.1)
    (compressed k l e f N H h) := by
  rintro ⟨v,t⟩ ⟨u,s⟩ he
  have hn : H v u ≠ 0 := by
    intro hz
    apply he
    change coupling (H v u) (h.degree v u) s t = 0
    generalize_proofs hp
    revert hp
    rw [hz]
    exact fun hp => coupling_zero hp s t
  exact ⟨(h.support _ _ hn).1,(h.support _ _ hn).2,coupling_degree _ (h.degree v u) s t⟩

variable [Fintype S] [Fintype T]

theorem polarized_action (w : Slots n → K) :
    N (Grad.splitForm w) =
      atFrame ((endpoint n l f)ᵀ * compressed k l e f N H h * endpoint n k e) w := by
  ext ⟨v,j⟩ ⟨u,i⟩
  have ep := polarize (readEntry N ⟨v,j⟩ ⟨u,i⟩)
    ((LinearMap.proj i).comp (e u).toLinearMap) ((LinearMap.proj j).comp (f v).toLinearMap)
    (H v u) (h.degree v u) (fun x => h.action x u v i j) w
  refine ep.trans ?_
  rw [at_mul,at_mul,Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single_of_mem u (mem_univ _)]
  · apply sum_congr rfl
    intro s _
    rw [endpoint_same,Matrix.mul_apply,Fintype.sum_sigma,sum_eq_single_of_mem v (mem_univ _),sum_mul]
    · apply sum_congr rfl
      intro t _
      change e u (faceProduct s w) i * f v (faceProduct t w) j * _ =
        atFrame (endpoint n l f) w ⟨v,t⟩ ⟨v,j⟩ * eval w (coupling (H v u) (h.degree v u) s t) *
          e u (faceProduct s w) i
      rw [endpoint_same]
      ring
    · intro b _ hb
      apply sum_eq_zero
      intro t _
      rw [show atFrame (endpoint n l f)ᵀ w ⟨v,j⟩ ⟨b,t⟩ = 0 from
        endpoint_other l f w (Ne.symm hb) t j,zero_mul]
  · intro b _ hb
    apply sum_eq_zero
    intro t _
    rw [endpoint_other k e w (Ne.symm hb) t i,mul_zero]

variable [∀ u, Fintype (E u)] [∀ v, Fintype (F v)]

include h in
theorem free_endpoint (hn : 2 ≤ n) (ha : a ≤ n) :
    (N (Grad.target K n)).rank ≤ U n a * splitRank N := by
  obtain ⟨w,hw⟩ := polarized_band k l e f (by omega) ha N _
    (compressed_band k l e f N H h) (polarized_action k l e f N H h)
  exact hw.trans (Nat.mul_le_mul_left _ (le_csSup (rank_bdd N) (Set.mem_range_self w)))

include h in
theorem free_endpoint_strict (ha : a + 3 ≤ n) :
    (N (Grad.target K n)).rank ≤ (2^(n-1)-1) * splitRank N :=
  (free_endpoint k l e f N H h (by omega) (by omega)).trans
    (Nat.mul_le_mul_right _ (strict ha))

include h in
theorem rank_quotient (hn : 2 ≤ n) (ha : a ≤ n) (hne : N ≠ 0) :
    quotient N ≤ U n a := by
  have hr := splitRank_pos N hne
  rw [quotient,div_le_iff₀ (by exact_mod_cast hr)]
  exact_mod_cast free_endpoint k l e f N H h hn ha

end
end PermPaper4Barriers.Band
