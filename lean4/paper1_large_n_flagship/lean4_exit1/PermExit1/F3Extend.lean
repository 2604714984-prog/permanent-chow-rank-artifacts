module

public import PermExit1.F3High

set_option maxHeartbeats 200000
@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset TensorProduct
universe u v
variable {K : Type u} [Field K] {n p ℓ : ℕ} {ι : Type v}
    {L : ι → Parent K n} {n2 : 2 ≤ n}
    {a : EvalFamily L n2} {hp : p+2 = ℓ} {he : 1 ≤ ℓ ∧ ℓ < n}
    (B : HighData L n2 p ℓ hp he a)

theorem extendThrough {X Y Z : Type*} [AddCommMonoid X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) (h : ker f ≤ ker g) :
    ∃ d : Y →ₗ[K] Z, ∀ x, d (f x) = g x := by
  let : AddCommGroup X := Module.addCommMonoidToAddCommGroup K
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨d,hd⟩ := (g.comp s).exists_extend
  refine ⟨d,fun x ↦ ?_⟩
  have e := LinearMap.congr_fun hd (f.rangeRestrict x)
  change d (f x) = g (s (f.rangeRestrict x)) at e
  rw [e, ← sub_eq_zero, ← map_sub]
  apply mem_ker.mp
  apply h
  rw [mem_ker, map_sub, sub_eq_zero]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict x))

theorem quadQuot [CharZero K] (P : Parent K n) (h : p+2 ≤ n) (Q : J_phys K n n2)
    (x : Op K n p) (u : Phi P p (Nat.le_of_add_right_le h))
    (hu : read P p (Nat.le_of_add_right_le h) x = (inRad P p (Nat.le_of_add_right_le h)).mkQ u) :
    read P (p+2) h (mulOp x Q.val) =
      (inRad P (p+2) h).mkQ (quadPhi P n2 p h Q u) := by
  obtain ⟨y,hy⟩ := u.property
  have e : u = (phi P p (Nat.le_of_add_right_le h)).rangeRestrict y := Subtype.ext hy.symm
  rw [e] at hu ⊢
  change read P p _ x = read P p _ y at hu
  have hs := read_mul_zero p (by omega) P (x-y) h Q.val (by rw [map_sub,hu,sub_self])
  have hv : quadPhi P n2 p h Q ((phi P p (Nat.le_of_add_right_le h)).rangeRestrict y) =
      (phi P (p+2) h).rangeRestrict (mulOp y Q.val) :=
    Subtype.ext (phi_mul P h y Q.val).symm
  rw [hv]
  rw [map_sub, LinearMap.sub_apply, map_sub, sub_eq_zero] at hs
  exact hs

def HighData.columnLift := B.actPack.μ₂.compl₂ ((Lp a B.early p (by omega)).subtype.comp B.Hlift)

abbrev HighData.fullProduct := highAction L B.high n2 p (by omega)

theorem liftedHigh [CharZero K] (Q : J_phys K n n2) (x : B.U) :
    readings a B.high (p+2) (by omega) (B.columnLift Q x) =
    sumQuot L B.high (p+2) (by omega) (B.fullProduct Q (B.π x)) := by
  have e : B.E (B.Hlift x) = B.ν (B.π x) := LinearMap.congr_fun B.sec x
  change (show ∀ i : B.high, Qi (L i) (p+2) (by omega) from _) = _
  funext i
  change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q (B.Hlift x).val)) = _
  rw [(B.actPack.two Q _).1 i]
  exact quadQuot (L i) _ Q _ (B.π x i) (congrFun e i)

theorem liftedEarly [CharZero K] (Q : J_phys K n n2) (x : B.U) :
    B.columnLift Q x ∈ Lp a B.early (p+2) (by omega) ⊓ ker (targetRead a (p+2) (by omega)) := by
  constructor
  · apply (mem_readings_ker _ _ _ _ _).mpr
    intro i hi
    change read (L i) (p+2) _ (a.e i _ (B.actPack.μ₂ Q (B.Hlift x).val)) = 0
    rw [(B.actPack.two Q _).1 i]
    exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp (B.Hlift x).property i hi)
  · apply mem_ker.mpr
    apply Subtype.ext
    change act (a.π _ (B.actPack.μ₂ Q (B.Hlift x).val)).val (target K n).val = 0
    rw [(B.actPack.two Q _).2, mulOp_val, act_mul, (mem_Ann _ n2 _).mp Q.property, map_zero]

theorem tensorError [CharZero K] (t : ↥(J_phys K n n2) ⊗[K] B.U) :
    TensorProduct.lift B.columnLift t ∈ Lp a B.early (p+2) (by omega) ⊓ ker (targetRead a (p+2) (by omega)) ∧
      readings a B.high (p+2) (by omega) (TensorProduct.lift B.columnLift t) -
      sumQuot L B.high (p+2) (by omega) (TensorProduct.lift B.fullProduct t) ∈ B.loss := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht =>
    rw [map_add,map_add,map_add,map_add,add_sub_add_comm]
    exact ⟨Submodule.add_mem _ hs.1 ht.1, B.loss.add_mem hs.2 ht.2⟩
  | tmul Q x =>
    simp only [TensorProduct.lift.tmul]
    refine ⟨liftedEarly B Q x, ?_⟩
    rw [liftedHigh, ← map_sub, ← map_sub]
    refine ⟨_, Submodule.apply_mem_map₂ _ (Submodule.mem_top : Q ∈ (⊤ : Submodule K _)) ?_,rfl⟩
    rw [mem_ker,map_sub,show B.π (B.π x) = B.π x from LinearMap.congr_fun B.idem x,sub_self]

def insertAt (L : ι → Parent K n) (D : Finset ι) (j : ℕ) (hj : j ≤ n) (i : D) :
    Phi (L i) j hj →ₗ[K] Uspace L D j hj := by
  classical
  exact LinearMap.single K (fun s : D ↦ ↥(Phi (L s) j hj)) i

theorem insertMul (i : B.high) (Q : J_phys K n n2) (x : Phi (L i) p (by omega)) :
    B.fullProduct Q (insertAt L B.high p (by omega) i x) =
    insertAt L B.high (p+2) (by omega) i (quadPhi (L i) n2 p (by omega) Q x) := by
  classical
  funext s
  change quadPhi (L s) n2 p _ Q (insertAt L B.high p _ i x s) = _
  by_cases h : s = i
  · subst s; simp [insertAt]
  · simp [insertAt,h]

abbrev HighData.output := Tuple L (n-(p+2)) ⧸ B.err

def ExtWitness (i : B.high) :=
  {f : Phi (L i) (p+2) (by omega) →ₗ[K] B.output //
    ∀ (Q : J_phys K n n2) (u : Phi (L i) p (by omega)),
      f (quadPhi (L i) n2 p (by omega) Q u) = B.err.mkQ
        (tuple a (p+2) (by omega) (B.actPack.μ₂ Q
          (B.Hlift (insertAt L B.high p (by omega) i u)).val))}

theorem extend [CharZero K] (i : B.high) : Nonempty (ExtWitness B i) := by
  let g := B.err.mkQ.comp ((tuple a (p+2) (by omega)).comp (TensorProduct.lift B.columnLift))
  have h : ker (TensorProduct.lift B.fullProduct) ≤ ker g := by
    intro t ht
    obtain ⟨h1,h2⟩ := tensorError B t
    rw [mem_ker] at ht
    rw [ht,map_zero,sub_zero] at h2
    apply mem_ker.mpr
    simp only [g,comp_apply]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨_,⟨h1,h2⟩,rfl⟩
  obtain ⟨d,hd⟩ := extendThrough (K := K) (X := ↥(J_phys K n n2) ⊗[K] B.U)
    (Y := Uspace L B.high (p+2) (by omega)) (Z := B.output) (TensorProduct.lift B.fullProduct) g h
  refine ⟨⟨d.comp (insertAt L B.high (p+2) (by omega) i), fun Q u ↦ ?_⟩⟩
  rw [comp_apply, ← insertMul]
  exact hd (Q ⊗ₜ[K] insertAt L B.high p (by omega) i u)

end PermExit1.F3
