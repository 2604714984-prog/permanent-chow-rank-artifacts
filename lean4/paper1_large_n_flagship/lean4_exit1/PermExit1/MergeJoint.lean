module

public import PermExit1.MergeHigh

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]
    {L : ι → Parent K n} {n2 : 2 ≤ n}

open F3
variable [CharZero K] {p : ℕ} {he : 1 ≤ p+2 ∧ p+2 < n}
  {a : EvalFamily L n2} (B : HighData L n2 p (p+2) rfl he a)

omit [Fintype ι] in
theorem tupleKer (a : EvalFamily L n2) (h : j ≤ n) (D : Finset ι) :
    ker (readings a D j h) = ker ((LinearMap.pi
      (fun i : D => LinearMap.proj i.val : ∀ _ : D, Tuple L (n-j) →ₗ[K] Hom K n (n-j))).comp
        (tuple a j h)) := by
  ext x
  rw [mem_readings_ker,mem_ker,funext_iff]
  have eq (i : ι) : singleRead a i j h x = 0 ↔ tuple a j h x i = 0 := by
    change read (L i) j h (a.e i j x) = 0 ↔ _
    rw [← mem_ker,read_ker]; rfl
  exact ⟨fun hx i => (eq i).mp (hx i i.2), fun hx i hi => (eq i).mpr (hx ⟨i,hi⟩)⟩

omit [Fintype ι] in
theorem tupleZero (a : EvalFamily L n2) (h : j ≤ n) (D : Finset ι) (x : a.columns j) :
    x ∈ ker (readings a D j h) ↔ ∀ i ∈ D, tuple a j h x i = 0 := by
  rw [tupleKer,mem_ker,funext_iff]
  exact ⟨fun hx i hi => hx ⟨i,hi⟩,fun hx i => hx i i.2⟩

def spare (a : EvalFamily L n2) (D : Finset ι) (j : ℕ) (h : j ≤ n) :=
  ker (targetRead a j h) ⊓ ker (readings a D j h)
def residual (a : EvalFamily L n2) (D : Finset ι) (j : ℕ) (h : j ≤ n) :=
  range ((tuple a j h).domRestrict (spare a D j h))

theorem residualRank (a : EvalFamily L n2) (D : Finset ι) (j : ℕ) (h : j ≤ n) :
    finrank K (residual a D j h) =
      rk ((readings a univ j h).domRestrict (ker (targetRead a j h))) -
      rk ((readings a D j h).domRestrict (ker (targetRead a j h))) := by
  let T := ker (targetRead a j h)
  have e : spare a D j h ⊓ ker (tuple a j h) = T ⊓ ker (readings a univ j h) := by
    ext x
    simp only [spare,Submodule.mem_inf,tupleZero,mem_univ,forall_const,T]
    constructor
    · exact fun h => ⟨h.1.1,fun i => congrFun (mem_ker.mp h.2) i⟩
    · exact fun h => ⟨⟨h.1,fun i _ => h.2 i⟩,mem_ker.mpr (funext h.2)⟩
  have u := restrict_rank_add (tuple a j h) (spare a D j h)
  rw [e] at u
  have v := restrict_rank_add (readings a univ j h) T
  have w := restrict_rank_add (readings a D j h) T
  change _ + finrank K (spare a D j h) = _ at w
  unfold residual
  change rk _ = rk ((readings a univ j h).domRestrict T) - rk ((readings a D j h).domRestrict T)
  omega

include B in
theorem jointBound (D : Finset ι) (hi : n < (n-p)^2) :
    rk ((targetRead a p (by omega)).domRestrict (ker (readings a D p (by omega)))) ≤
      finrank K (J_phys K n n2) * finrank K (residual a D (p+2) (by omega)) := by
  let U := ker (readings a D p (by omega))
  let f := (tuple a p (by omega)).domRestrict U
  let V := range f
  let Z := (residual a D (p+2) (by omega)).map (polyTuple L (n-(p+2)))
  let r := finrank K (J_phys K n n2)
  let A := (jointMap L (n-p) n2).domRestrict V
  have h (q : Fin r) (x : V) : A x q ∈ Z := by
    obtain ⟨t,ht⟩ := x.property
    let Q := quadBasis K n n2 q
    let y := B.actPack.μ₂ Q t.val
    have hy : y ∈ spare a D (p+2) (by omega) := by
      rw [spare,Submodule.mem_inf]
      constructor
      · rw [mem_ker]
        apply Subtype.ext
        change act (a.π _ y).val (target K n).val = 0
        unfold y
        rw [(B.actPack.two Q _).2,mulOp_val,act_mul,(mem_Ann _ n2 _).mp Q.property,map_zero]
      · rw [mem_readings_ker]
        intro i hi
        change read (L i) _ _ (a.e i _ y) = 0
        unfold y
        rw [(B.actPack.two Q _).1 i]
        exact read_mul_zero p _ _ _ _ _ ((mem_readings_ker _ _ _ _ _).mp t.2 i hi)
    refine ⟨tuple a (p+2) (by omega) y,⟨⟨y,hy⟩,rfl⟩,?_⟩
    funext i
    change act (a.e i _ y).val (term (L i)).val = act Q.val.val (x.val i).val
    rw [← ht]
    unfold y
    rw [(B.actPack.two Q _).1 i,mulOp_val,mul_comm,act_mul]; rfl
  let F : V →ₗ[K] (Fin r → Z) :=
    LinearMap.pi fun q ↦ ((LinearMap.proj q).comp A).codRestrict Z (h q)
  have hf : Function.Injective F := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨t,ht⟩ := x.property
    apply Subtype.ext
    funext i
    change x.val i = 0
    by_contra hn
    have hk (Q : Op K n 2) (hq : Q ∈ J_phys K n n2) : act Q.val (x.val i).val = 0 := by
      let g := ((act.flip (x.val i).val).domRestrict (opSpace K n 2)).domRestrict (J_phys K n n2)
      have heq : g = 0 := (quadBasis K n n2).ext fun q ↦
        congrFun (congrArg (fun z : Z ↦ z.val) (congrFun hx q)) i
      exact LinearMap.congr_fun heq ⟨Q,hq⟩
    have hj := board_rank n2 (Nat.sub_le _ _) _ hn hk
    rw [← ht] at hj
    exact hi.not_ge (hj.trans (termFirst (L i) (by omega : p ≤ n) (a.e i p t.val)))
  have ht := finrank_le_finrank_of_injective hf
  rw [finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at ht
  obtain ⟨R,hR⟩ := B.recov p (by simp) (by omega)
  have le : range ((targetRead a p (by omega)).domRestrict U) ≤ V.map R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,mem_range_self _ x,hR x.val⟩
  exact ((Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)).trans
    (ht.trans (Nat.mul_le_mul_left _ (Submodule.finrank_map_le _ _)))

theorem hitChoose {d b : ℕ} (hits : ∀ i < b, n-i ≤ 3*(d-i)) :
    n.choose b ≤ 3^b * d.choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have z := ih fun i hi => hits _ (by omega)
    apply le_of_mul_le_mul_right _ (Nat.succ_pos b)
    rw [Nat.choose_succ_right_eq,mul_assoc,Nat.choose_succ_right_eq,pow_succ]
    exact (Nat.mul_le_mul z (hits b (by omega))).trans_eq (by ring)

theorem boardBound (wf : WitnessFamily B) (s : PermExit1P3.BoardScale n p (p+2)) :
    finrank K (Sdagger B wf) ≤ 9^(Nat.sqrt n+1) * (Nat.sqrt n+1)^2 *
      finrank K (J_phys K n n2) * n^2 * finrank K B.err := by
  let b := Nat.sqrt n+1
  let X := b^2 * finrank K (J_phys K n n2) * n^2 * finrank K B.err
  have hb : b ≤ n-p := s.board.2.2
  have a := boardAverage ⟨hb,Nat.sub_le _ _⟩ _ (daggerPolar B wf)
  have e := a.trans (sum_le_sum fun D _ => oneBoard B wf D s.board.1 s.inject.1)
  rw [sum_const,card_univ,Board.card_at,smul_eq_mul] at e
  have t : n.choose b ≤ 3^b * (n-p).choose b := hitChoose fun i hi => (s.hit i hi).1
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.choose_pos hb) 2)
  refine e.trans ((Nat.mul_le_mul_right X (Nat.pow_le_pow_left t 2)).trans_eq ?_)
  change (3^b * (n-p).choose b)^2 * X = 9^b * b^2 * _ * n^2 * _ * _
  rw [mul_pow,← pow_mul,mul_comm b 2,pow_mul]
  unfold X
  ring

end Perm86.Merge
