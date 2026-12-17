module

public import PermExit1
public import PermExit1P3C

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

def op (K : Type u) [Field K] (n j : ℕ) :
    PermExit1P3C.Op K n j ≃ₗ[K] Op K n j := PermExit1P3C.opToHom K n j

theorem term_eq (P : Parent K n) : PermExit1P3C.term K n P = term P := by
  apply Subtype.ext
  change PermExit1P3C.termPoly K n P = _
  simp only [PermExit1P3C.termPoly,PermExit1P3C.linearForm,term_apply,linear_apply,MvPolynomial.smul_eq_C_mul]

theorem target_eq (K : Type u) [Field K] (n : ℕ) : PermExit1P3C.target K n = target K n := rfl

theorem act_eq (x y : Poly K n) : PermExit1P3C.act K n x y = act x y := by
  induction x using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,hf,hg]
  | monomial α a =>
    induction y using MvPolynomial.induction_on' with
    | add f g hf hg => rw [map_add,map_add,hf,hg]
    | monomial β b => rw [PermExit1P3C.act_monomial,act_monomial]; rfl

theorem diff_eq {d : ℕ} (h : j ≤ d) (x : PermExit1P3C.Op K n j) (y : Hom K n d) :
    PermExit1P3C.diff K n j d h x y = diff h (op K n j x) y := Subtype.ext (act_eq _ _)

theorem ann_eq (h : 2 ≤ n) (Q : PermExit1P3C.Op K n 2) :
    Q ∈ PermExit1P3C.J_phys K n h ↔ op K n 2 Q ∈ J_phys K n h := by
  change PermExit1P3C.diff K n 2 n h Q (PermExit1P3C.target K n) = 0 ↔ diff h _ (target K n) = 0
  rw [diff_eq,target_eq]

def col (K : Type u) [Field K] (n : ℕ) (t : Bool) (j : ℕ) :
    PermExit1P3C.evalSpace K n t j ≃ₗ[K] columnSpace K n t j := by
  cases t
  · exact op K n j
  · unfold columnSpace
    by_cases h : 1 ≤ j ∧ j ≤ n
    · rw [ite_eq_left h]
      exact (PermExit1P3C.markedEquivTrue K h).trans (LinearEquiv.piCongrRight (fun _ => op K n (j-1)))
    · rw [ite_eq_right h]
      change PermExit1P3C.markedSpaceAux K n j (PermExit1P3C.markedGuard n j) ≃ₗ[K] (Fin 0 → K)
      rw [PermExit1P3C.markedGuard_eq_false h]
      exact LinearEquiv.refl K (Fin 0 → K)

theorem commuteOp {k : ℕ} (Q : PermExit1P3C.Op K n k) (x : PermExit1P3C.Op K n j) :
    op K n (j+k) (PermExit1P3C.opTransport (by omega) (PermExit1P3C.mulOp K n k j Q x)) =
      mulOp (op K n j x) (op K n k Q) := by
  apply Subtype.ext
  change (PermExit1P3C.opTransport _ _).val.val = _
  rw [PermExit1P3C.opTransport_val,PermExit1P3C.mulOp_val,mul_comm]
  rfl

variable [CharZero K] (a : PermExit1P3C.EvalFamily K n ι L n2)
def family : EvalFamily L n2 where
  valid := a.valid
  tagged := a.tagged
  e i j := (op K n j).toLinearMap.comp
    ((a.e i j).comp (col K n a.tagged j).symm.toLinearMap)
  π j := (op K n j).toLinearMap.comp ((a.π j).comp (col K n a.tagged j).symm.toLinearMap)
  multQ j hj v w Q hQ := by
    obtain ⟨q,rfl⟩ := (op K n 2).surjective Q
    obtain ⟨m,hm⟩ := a.multQ j hj v w q ((ann_eq n2 q).mpr hQ)
    refine ⟨(col K n a.tagged (j+2)).toLinearMap.comp
      (m.comp (col K n a.tagged j).symm.toLinearMap), ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := (col K n a.tagged j).surjective y
    simp only [comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      (hm x).1,(hm x).2,commuteOp]
    exact ⟨fun _ => trivial,trivial⟩

theorem family_ord (L : ι → Parent K n) (h : 2 ≤ n) :
    family (PermExit1P3C.ordinary K n ι L h) = ordinary L h := rfl

abbrev cols (j : ℕ) : PermExit1P3C.evalSpace K n a.tagged j ≃ₗ[K] (family a).columns j :=
  col K n a.tagged j

theorem eval_col (i : ι) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    (family a).e i j (cols a j x) = op K n j (a.e i j x) := by
  change op K n j (a.e i j ((cols a j).symm (cols a j x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem pi_col (x : PermExit1P3C.evalSpace K n a.tagged j) :
    (family a).π j (cols a j x) = op K n j (a.π j x) := by
  change op K n j (a.π j ((cols a j).symm (cols a j x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem target_col (hj : j ≤ n) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    targetRead (family a) j hj (cols a j x) = PermExit1P3C.targetMap a j hj x := by
  change diff hj ((family a).π _ _) (target K n) = PermExit1P3C.diff K n j n hj _ _
  rw [pi_col,diff_eq,target_eq]

theorem tuple_col (hj : j ≤ n) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    F3.tuple (family a) j hj (cols a j x) = PermExit1P3C.fullTupleMap a j hj x := by
  funext i
  change diff hj ((family a).e i j _) (term (L i)) = PermExit1P3C.diff K n j n hj _ _
  rw [eval_col,diff_eq,term_eq]

theorem ker_col (D : Finset ι) (hj : j ≤ n) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    readings (family a) D j hj (cols a j x) = 0 ↔ PermExit1P3C.evalMap a D j hj x = 0 := by
  rw [← mem_ker,mem_readings_ker]
  have aux (i : ι) : singleRead (family a) i j hj (cols a j x) = 0 ↔
      PermExit1P3C.diff K n j n hj (a.e i j x) (PermExit1P3C.term K n (L i)) = 0 := by
    change read (L i) j hj ((family a).e i _ _) = 0 ↔ _
    rw [eval_col,← mem_ker,read_ker,diff_eq,term_eq]
    rfl
  simp only [aux]
  exact ⟨fun H => funext fun i => H i i.property,fun H i hi => congrFun H ⟨i,hi⟩⟩

omit [CharZero K] in
theorem restrictRank {X Y V W : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : X ≃ₗ[K] Y) (U : Submodule K X) (S : Submodule K Y)
    (f : X →ₗ[K] V) (g : Y →ₗ[K] W)
    (hu : ∀ x, e x ∈ S ↔ x ∈ U) (hf : ∀ x, g (e x) = 0 ↔ f x = 0) :
    rk (g.domRestrict S) = rk (f.domRestrict U) := by
  let r := (e.toLinearMap.comp U.subtype).codRestrict S (fun x => (hu x).mpr x.2)
  apply rank_transfer r
  · intro y
    obtain ⟨x,hx⟩ := e.surjective y.val
    exact ⟨⟨x,(hu x).mp (hx.symm ▸ y.property : e x ∈ S)⟩, Subtype.ext hx⟩
  · exact fun x => hf x

variable (D : Finset ι) (i : ι) (j : ℕ) (hj : j ≤ n)

theorem z_eq : rk (readings (family a) D j hj) = PermExit1P3C.zRank a D j hj :=
  rank_transfer (cols a j).toLinearMap _ (PermExit1P3C.evalMap a D j hj) (cols a j).surjective (ker_col a D hj)

theorem k_eq : rk ((readings (family a) D j hj).domRestrict
    (ker (targetRead (family a) j hj))) = PermExit1P3C.kRank a D j hj :=
  restrictRank (cols a j) (ker (PermExit1P3C.targetMap a j hj)) _ (PermExit1P3C.evalMap a D j hj) _
    (fun x => by rw [mem_ker,mem_ker,target_col]) (ker_col a D hj)

theorem r_eq : rk ((targetRead (family a) j hj).domRestrict
    (ker (readings (family a) D j hj))) = PermExit1P3C.RRank a D j hj :=
  restrictRank (cols a j) (ker (PermExit1P3C.evalMap a D j hj)) _ (PermExit1P3C.targetMap a j hj) _
    (ker_col a D hj) (fun x => by rw [target_col])

theorem c_eq : contact (readings (family a) D j hj) (targetRead (family a) j hj) = PermExit1P3C.cRank a D j hj := by
  apply Nat.add_left_cancel (n := PermExit1P3C.kRank a D j hj)
  rw [(PermExit1P3C.contact_eq a D j hj).1,← k_eq,← z_eq]
  exact (contact_eq _ _).1

theorem inc_eq : finrank K (Vij (family a) D i j hj) = PermExit1P3C.vInc a D i j hj ∧
    finrank K (Nij (family a) D i j hj) = PermExit1P3C.bInc a D i j hj := by
  classical
  have z := (increment (family a) D i j hj).1
  have k := (increment (family a) D i j hj).2.1
  rw [z_eq,z_eq,(PermExit1P3C.increment a D i j hj).1] at z
  rw [k_eq,k_eq,(PermExit1P3C.increment a D i j hj).2.1] at k
  exact ⟨Nat.add_left_cancel z.symm,Nat.add_left_cancel k.symm⟩

theorem cover_eq (L : ι → Parent K n) (h : 1 ≤ n) :
    T0 L h ↔ PermExit1P3C.T0 K n ι L h := by
  have eq (y : Hom K n n) : range ((PermExit1P3C.diff K n 1 n h).flip y) = range ((diff h).flip y) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨op K n 1 x,(diff_eq h x y).symm⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨t,rfl⟩ := (op K n 1).surjective x
      exact ⟨t,diff_eq h t y⟩
  simp only [T0,PermExit1P3C.T0,eq,target_eq,term_eq,F4_0.sum_spaces,Finset.mem_univ, iSup_pos]

end Perm86.Merge
