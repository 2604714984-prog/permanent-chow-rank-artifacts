module

public import PermExit1.F4Axis

set_option maxHeartbeats 500000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap MvPolynomial
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem dir_read (P : Parent K n) (o : Bool) (a : Fin n) (x : Fin n → K) (t) :
    slotMap P (dir K o a x).val {t} = row P o a x t := by
  simp [dir,cellOp,slotMap_X,row_apply]

theorem dir_coeff (o : Bool) (a : Fin n) (x : Fin n → K) (b i : Fin n) :
    (dir K o a x).val.coeff (Finsupp.single (pos o b i) 1) = if a = b then x i else 0 := by
  cases o <;> by_cases ab : a = b <;>
    simp [dir,cellOp,pos,coeff_X,Finsupp.single_eq_single_iff,ab,Ne.symm]

variable [CharZero K]

theorem radical (P : Parent K n) (hn : 2 ≤ n) (li : LinearIndependent K P)
    (o : Bool) (a : Fin n) (ha : Active P o a) (x : Fin n → K) :
    row P o a x = 0 ↔ ∀ y, act (quad o a x y).val (term P).val = 0 := by
  have e (y) : act (quad o a x y).val (term P).val = 0 ↔
      ∀ b c, b ≠ c → row P o a x b * row P o a y c + row P o a x c * row P o a y b = 0 := by
    rw [pair_zero P hn li]
    refine forall_congr' fun b => forall_congr' fun c => forall_congr' fun bc => ?_
    rw [quad_read _ _ _ _ _ bc]
  simp_rw [e]
  constructor
  · intro h; simp [h]
  intro h
  by_contra ne
  obtain ⟨b,hb⟩ := Function.ne_iff.mp ne
  change row P o a x b ≠ 0 at hb
  have hs (c) (bc : b ≠ c) : row P o a x c = 0 := by
    have he := h x b c bc
    rw [mul_comm (row P o a x c),← two_mul] at he
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left hb
  have he (y) (c) (bc : b ≠ c) : row P o a y c = 0 := by
    have hh := h y b c bc
    rw [hs c bc,zero_mul,add_zero] at hh
    exact (mul_eq_zero.mp hh).resolve_left hb
  obtain ⟨u,v,hu⟩ := ha
  apply hu
  rw [pair_zero P hn li]
  intro i j ij
  rw [quad_read _ _ _ _ _ ij]
  by_cases bi : b = i
  · simp [he _ j (bi ▸ ij)]
  · simp [he _ i bi]

theorem row_iso (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (full : Full L n3 D) (sp : Span L n3 D) (same : Same L n3 D)
    (o : Bool) (a : Fin n) (ha : ∀ i ∈ D, Active (L i) o a) (i : D) :
    Function.Injective (row (L i) o a) := by
  have hn : 2 ≤ n := by omega
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hm (k) (hk : k ∈ D) : row (L k) o a x = 0 := by
    rw [radical _ hn (full k hk).1 _ _ (ha k hk)]
    intro y
    exact (same i i.property k hk _ (quad_mem hn o a x y)).mp
      ((radical _ hn (full i i.property).1 _ _ (ha i i.property) x).mp hx y)
  have he := span_detect L n3 D sp (dir K o a x) (by
    intro k hk t;rw [dir_read,hm k hk];rfl)
  funext j
  have hc := dir_coeff o a x a j
  simpa [he] using hc.symm

omit [CharZero K] in
theorem row_basis (n3 : 3 ≤ n) (P : Parent K n) (o : Bool) (a : Fin n)
    (hin : Function.Injective (row P o a)) :
    ∃ u : F4_T.T.FrameBasis K n, ∀ b j, u b j = P b (pos o a j) := by
  let v := fun b j => P b (pos o a j)
  have li : LinearIndependent K v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg b
    obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp hin) (Pi.single b 1)
    have he : ∑ i, g i * row P o a x i = 0 := by
      simp only [row_apply,mul_sum]
      rw [sum_comm]
      apply sum_eq_zero
      intro j _
      have hc := congrFun hg j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,Pi.zero_apply] at hc
      simp_rw [mul_left_comm (g _) (x j),← mul_sum,hc,mul_zero]
    simpa [hx,Pi.single_apply] using he
  let : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank li (Module.finrank_pi K).symm,by rw [coe_basisOfLinearIndependentOfCardEqFinrank];exact fun _ _ => rfl⟩

theorem row_match (P Q : Parent K n) (n3 : 3 ≤ n) (o : Bool) (a : Fin n)
    (hp : LinearIndependent K P) (hq : LinearIndependent K Q)
    (hi : Function.Injective (row Q o a))
    (e : (Fin n → K) ≃ₗ[K] (Fin n → K)) (he : ∀ x, row P o a (e x) = x)
    (same : ∀ q ∈ J_phys K n (by omega), act q.val (term P).val = 0 ↔ act q.val (term Q).val = 0) :
    ∃ π : Equiv.Perm (Fin n), ∃ r : Fin n → Kˣ, ∀ x b,
      row Q o a x (π b) = (r b : K) * row P o a x b := by
  have hn : 2 ≤ n := by omega
  let v := fun b => row Q o a (e (Pi.single b 1))
  have nz (b) : v b ≠ 0 := by
    intro h
    have h₁ := hi (h.trans (map_zero _).symm)
    have h₂ := e.injective (h₁.trans (map_zero _).symm)
    simpa using congrFun h₂ b
  have pair (b i j : Fin n) (ij : i ≠ j) : v b i * v b j = 0 := by
    let x := e (Pi.single b 1)
    have h : act (quad o a x x).val (term P).val = 0 := by
      rw [pair_zero P hn hp]
      intro t u tu
      rw [quad_read _ _ _ _ _ tu,he]
      by_cases ht : t = b
      · simp [ht,show u ≠ b from fun h => tu (ht.trans h.symm)]
      · simp [Pi.single_apply,ht]
    have hh := (pair_zero Q hn hq _).mp ((same _ (quad_mem hn o a x x)).mp h) i j ij
    rw [quad_read _ _ _ _ _ ij,mul_comm _ (row Q o a x i),← two_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  choose f hf using fun b => Function.ne_iff.mp (nz b)
  have ne (b) : v b (f b) ≠ 0 := hf b
  have supp (b i) (h : i ≠ f b) : v b i = 0 :=
    (mul_eq_zero.mp (pair b i _ h)).resolve_right (ne b)
  have inj : Function.Injective f := by
    intro b c bc
    by_contra h
    have heq : v c (f c) • v b = v b (f b) • v c := by
      funext i
      by_cases hi : i = f b
      · rw [hi,bc];exact mul_comm _ _
      simp [supp b i hi,supp c i (bc ▸ hi)]
    unfold v at heq
    rw [← map_smul (row Q o a),← map_smul (row Q o a)] at heq
    have heq' := hi heq
    rw [← map_smul,← map_smul] at heq'
    have hc := congrFun (e.injective heq') b
    exact ne c (by simpa [Pi.single_apply,h,v] using hc)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),
    fun b => Units.mk0 _ (ne b),fun x b => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [he]
  conv_lhs => rw [← (Pi.basisFun K _).sum_repr y]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Pi.basisFun_repr,Pi.basisFun_apply,Equiv.ofBijective_apply,Units.val_mk0]
  rw [sum_eq_single b]
  · exact mul_comm _ _
  · intro j _ hj
    exact mul_eq_zero_of_right _ (supp j _ (inj.ne hj.symm))
  · simp

end PermExit1.F4_0
