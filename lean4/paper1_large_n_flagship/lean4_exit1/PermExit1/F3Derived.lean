module

public import Mathlib.RingTheory.TensorProduct.Finite
public import PermExit1.F3Mark
public import PermExit1.F3Pivots

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Board MvPolynomial

variable {K : Type*} [Field K] {n p ℓ b : ℕ} {ι : Type*}
    {L : ι → Parent K n} {n2 : 2 ≤ n} {a : EvalFamily L n2} {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)


open TensorProduct

theorem pairBound {X Y Z : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
    (f : X →ₗ[K] Y →ₗ[K] Z) (S : Submodule K Y) [FiniteDimensional K S] :
    finrank K (Submodule.map₂ f ⊤ S) ≤ finrank K X * finrank K S := by
  let g := TensorProduct.lift (f.compl₂ S.subtype)
  have he : Submodule.map₂ f ⊤ S ≤ range g := by
    apply Submodule.map₂_le.mpr
    intro x _ y hy
    exact ⟨x ⊗ₜ[K] (⟨y,hy⟩ : S),rfl⟩
  simpa only [Module.finrank_tensorProduct] using
    (Submodule.finrank_mono he).trans (finrank_range_le g)

theorem derrBound [Fintype ι] : finrank K B.derr ≤ n^2 * finrank K B.err := by
  have h : finrank K (Op K n 1) = n^2 := by
    change finrank K (Hom K n 1) = _
    rw [← (linear K n).finrank_eq,finrank_pi]
    simp [Cell,pow_two]
  rw [HighData.derr,← h]
  exact pairBound B.delta B.err

theorem termFirst (P : Parent K n) {d : ℕ} (hd : d ≤ n) (x : Op K n d) :
    rk (Board.first (diff hd x (term P))) ≤ n := by
  have hker : ker (onSlots P) ≤ ker (Board.first (diff hd x (term P))) := by
    intro f hf
    change act f.val (act x.val (term P).val) = 0
    rw [← act_mul,mul_comm,act_mul,term_apply]
    suffices act f.val (∏ i, (linear K n (P i)).val) = 0 by rw [this,map_zero]
    generalize (univ : Finset (Fin n)) = s
    induction s using Finset.induction_on with
    | empty =>
      simp only [prod_empty]
      have h := firstRule f 1 1
      simp at h
      exact h
    | insert i s hi ih =>
      rw [prod_insert hi,firstRule,slotZero _ _ hf,ih,zero_mul,mul_zero,add_zero]
  have h := Submodule.finrank_mono hker
  have h1 := (onSlots P).finrank_range_add_finrank_ker
  have h2 := (Board.first (diff hd x (term P))).finrank_range_add_finrank_ker
  have h3 := Submodule.finrank_le (range (onSlots P))
  rw [finrank_pi,Fintype.card_fin] at h3
  unfold rk
  omega

def inError (y : Tuple L (n-(p+1))) :=
  ∀ Q : J_phys K n n2, ∃ z ∈ B.derr, ∀ i, (z i).val = act Q.val.val (y i).val

def derivedSpace : Submodule K (Tuple L (n-(p+1))) where
  carrier := {y | y ∈ range (tuple a (p+1) (by omega)) ∧ inError B y}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ ↦ ⟨0,B.derr.zero_mem,by simp⟩⟩
  add_mem' := by
    rintro y w ⟨hy,h⟩ ⟨hw,g⟩
    refine ⟨Submodule.add_mem _ hy hw,fun Q ↦ ?_⟩
    obtain ⟨z,hz,e⟩ := h Q
    obtain ⟨t,ht,r⟩ := g Q
    exact ⟨z+t,B.derr.add_mem hz ht,by simp [e,r]⟩
  smul_mem' := by
    rintro c y ⟨hy,h⟩
    refine ⟨Submodule.smul_mem _ c hy,fun Q ↦ ?_⟩
    obtain ⟨z,hz,e⟩ := h Q
    exact ⟨c • z,B.derr.smul_mem c hz,by simp [e]⟩


def polyTuple (L : ι → Parent K n) (d : ℕ) : Tuple L d →ₗ[K] (ι → Poly K n) :=
  LinearMap.pi fun i ↦ (homogeneousSubmodule (Cell n) K d).subtype.comp (LinearMap.proj i)

theorem derivedBound [CharZero K] [Fintype ι] (hi : n < (n-p-1)^2) :
    finrank K (derivedSpace B) ≤ finrank K (J_phys K n n2) * (n^2 * finrank K B.err) := by
  let Z := B.derr.map (polyTuple L (n-(p+2)-1))
  let r := finrank K (J_phys K n n2)
  let A := (jointMap L (n-(p+1)) n2).domRestrict (derivedSpace B)
  have h (q : Fin r) (x : derivedSpace B) : A x q ∈ Z := by
    obtain ⟨z,hz,e⟩ := x.property.2 (quadBasis K n n2 q)
    exact ⟨z,hz,funext e⟩
  let F : derivedSpace B →ₗ[K] (Fin r → Z) :=
    LinearMap.pi fun q ↦ ((LinearMap.proj q).comp A).codRestrict Z (h q)
  have hf : Function.Injective F := by
    intro y z hEq
    apply sub_eq_zero.mp
    let x := y - z
    have hx : F x = 0 := by
      apply add_right_cancel (b := F z)
      rw [← map_add,show x + z = y from sub_add_cancel y z,hEq,zero_add]
    change x = 0
    obtain ⟨t,ht⟩ := x.property.1
    apply Subtype.ext
    funext i
    change x.val i = 0
    by_contra hn
    have hk (Q : Op K n 2) (hq : Q ∈ J_phys K n n2) : act Q.val (x.val i).val = 0 := by
      let f := ((act.flip (x.val i).val).domRestrict (opSpace K n 2)).domRestrict (J_phys K n n2)
      have heq : f = 0 := (quadBasis K n n2).ext fun q ↦
        congrFun (congrArg (fun z : Z ↦ z.val) (congrFun hx q)) i
      exact LinearMap.congr_fun heq ⟨Q,hq⟩
    have hj := board_rank n2 (Nat.sub_le _ _) _ hn hk
    rw [← ht] at hj
    have hk' := hj.trans (termFirst (L i) (by omega : p+1 ≤ n) (a.e i (p+1) t))
    rw [← Nat.sub_sub] at hk'
    omega
  have ht := finrank_le_finrank_of_injective hf
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  exact ht.trans (Nat.mul_le_mul_left _ ((Submodule.finrank_map_le _ _).trans (derrBound B)))


/-- The bound below only needs the annihilation part of each local witness. -/
structure WitnessFamily where
  U : ∀ i : B.high, Submodule K (Phi (L i) p (by omega))
  kills : ∀ i u, u ∈ U i → ∀ f, phi (L i) 1 (by omega) f = 0 →
    ∀ Q : J_phys K n n2, markedWord (L i) n2 (p+2) (by omega) f
      (quadPhi (L i) n2 p (by omega) Q u) = 0

def eligible (x : a.columns p) (f : Op K n 1) :=
  ∀ Q, B.delta f (tuple a (p+2) (by omega) (B.actPack.μ₂ Q x)) ∈ B.derr

theorem eligibleTuple (x : a.columns p) (f : Op K n 1) (h : eligible B x f) :
    tuple a (p+1) (by omega) (B.actPack.μ₁ p (.inl rfl) f x) ∈ derivedSpace B := by
  refine ⟨mem_range_self _ _,fun Q ↦ ⟨_,h Q,?_⟩⟩
  intro i
  change act f.val (act (a.e i _ (B.actPack.μ₂ Q x)).val (term (L i)).val) =
    act Q.val.val (act (a.e i _ (B.actPack.μ₁ p (.inl rfl) f x)).val (term (L i)).val)
  rw [(B.actPack.two Q x).1 i,(B.actPack.one _ _ f x).1 i,
    mulOp_val,mulOp_val,← act_mul,← act_mul]
  exact congrArg (fun t : Poly K n ↦ act t (term (L i)).val)
    (show f.val * ((a.e i p x).val * Q.val.val) = Q.val.val * ((a.e i p x).val * f.val) by ring)

theorem earlyEligible [CharZero K] (x : ker B.E) (f : Op K n 1) : eligible B x.val.val f := by
  intro Q
  apply Submodule.apply_mem_map₂ _ Submodule.mem_top
  refine ⟨_,⟨⟨?_,?_⟩,?_⟩,rfl⟩
  · apply (mem_readings_ker _ _ _ _ _).mpr
    intro i hi
    change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q x.val.val)) = 0
    rw [(B.actPack.two Q _).1 i]
    exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp x.val.property i hi)
  · apply mem_ker.mpr
    apply Subtype.ext
    change act (a.π _ (B.actPack.μ₂ Q x.val.val)).val (target K n).val = 0
    rw [(B.actPack.two Q _).2, mulOp_val, act_mul, (mem_Ann _ n2 _).mp Q.property, map_zero]
  · suffices h : B.actPack.μ₂ Q x.val.val ∈ ker (readings a B.high (p+2) (by omega)) by
      exact show readings a B.high (p+2) _ _ ∈ B.loss by rw [mem_ker.mp h]; exact B.loss.zero_mem
    apply (mem_readings_ker _ _ _ _ _).mpr
    intro i hi
    change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q x.val.val)) = 0
    rw [(B.actPack.two Q _).1 i]
    have hx : x.val.val ∈ ker (readings a B.high p (by omega)) := x.property
    exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp hx i hi)

theorem highEligible [CharZero K] (wf : WitnessFamily B) (i : B.high) (u : wf.U i)
    (f : Op K n 1) (hf : phi (L i) 1 (by omega) f = 0) :
    eligible B (B.Hlift (insertAt L B.high p (by omega) i u.val)).val f := by
  obtain ⟨A⟩ := extend B i
  obtain ⟨ψ,hψ⟩ := markDescend B i A
  intro Q
  have h := (hψ f).2 Q u.val
  rw [wf.kills i u.val u.property f hf Q,map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).mp h.symm

end PermExit1.F3
