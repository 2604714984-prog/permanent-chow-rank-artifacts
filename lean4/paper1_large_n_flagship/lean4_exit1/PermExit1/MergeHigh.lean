module

public import PermExit1.MergeSlots
public import PermExit1.MergeOrder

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
variable [CharZero K] {a : PermExit1P3C.EvalFamily K n ι L n2}
    {p : ℕ} {he : 1 ≤ p+2 ∧ p+2 < n}

def quadEquiv (K : Type u) [Field K] (n : ℕ) (h : 2 ≤ n) :
    PermExit1P3C.J_phys K n h ≃ₗ[K] J_phys K n h :=
  (op K n 2).ofSubmodules _ _ (by
    ext x
    obtain ⟨q,rfl⟩ := (op K n 2).surjective x
    constructor
    · rintro ⟨t,ht,eq⟩
      obtain rfl := (op K n 2).injective eq
      exact (ann_eq h _).mp ht
    · exact fun hx => ⟨q,(ann_eq h q).mpr hx,rfl⟩)

def actCol {d : ℕ} {V V' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V')
    (f : V →ₗ[K] PermExit1P3C.evalSpace K n a.tagged j →ₗ[K] PermExit1P3C.evalSpace K n a.tagged (j+d)) :
    V' →ₗ[K] (family a).columns j →ₗ[K] (family a).columns (j+d) :=
  LinearMap.mk₂ K (fun q x => cols a _ (f (e.symm q) ((cols a j).symm x)))
    (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)

theorem actCol_eq {d : ℕ} {V V' : Type*} [AddCommGroup V] [Module K V]
    [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V')
    (f : V →ₗ[K] PermExit1P3C.evalSpace K n a.tagged j →ₗ[K] PermExit1P3C.evalSpace K n a.tagged (j+d))
    (q : V) (x : PermExit1P3C.evalSpace K n a.tagged j) :
    actCol (a:=a) e f (e q) (cols a j x) = cols a (j+d) (f q x) := by
  change cols a _ (f (e.symm (e q)) ((cols a j).symm (cols a j x))) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]

def quadAct (A : PermExit1P3C.ActPack K n ι L n2 a p (p+2) rfl he) :
    J_phys K n n2 →ₗ[K] (family a).columns p →ₗ[K] (family a).columns (p+2) :=
  actCol (K:=K) (a:=a) (j:=p) (d:=2) (V:=PermExit1P3C.J_phys K n n2)
    (V':=J_phys K n n2) (quadEquiv K n n2) A.μ2

def actions (A : PermExit1P3C.ActPack K n ι L n2 a p (p+2) rfl he) : ElimAction (family a) p where
  μ₁ j _ := if h : j = p then h.symm ▸ actCol (a:=a) (j:=p) (d:=1) (op K n 1) A.μ1_p
    else if h : j = p+1 then h.symm ▸ actCol (a:=a) (j:=p+1) (d:=1) (op K n 1) A.μ1_p1
    else 0
  μ₂ := quadAct A
  one := by
    intro j hj f x
    obtain ⟨q,rfl⟩ := (op K n 1).surjective f
    obtain ⟨z,rfl⟩ := (cols a j).surjective x
    rcases hj with rfl|rfl
    · simp only [dite_true,actCol_eq,eval_col,pi_col,(A.compat_p q z).1,
        (A.compat_p q z).2,commuteOp]
      exact ⟨fun _ => trivial,trivial⟩
    · simp only [dite_true,dite_eq_right (Nat.succ_ne_self _),actCol_eq,eval_col,pi_col,
        (A.compat_p1 q z).1,(A.compat_p1 q z).2,commuteOp]
      exact ⟨fun _ => trivial,trivial⟩
  two := by
    intro Q x
    obtain ⟨q,rfl⟩ := (quadEquiv K n n2).surjective Q
    obtain ⟨z,rfl⟩ := (cols a p).surjective x
    simp only [quadAct,actCol_eq,eval_col,pi_col,(A.compat_2 q z).1,(A.compat_2 q z).2,commuteOp]
    exact ⟨fun _ => rfl,rfl⟩

def pre (a : PermExit1P3C.EvalFamily K n ι L n2) (D : Finset ι) (hj : j ≤ n) :
    PermExit1P3C.highPre a D j hj ≃ₗ[K] Lp (family a) D j hj :=
  (cols a j).ofSubmodules _ _ (by
    ext y
    obtain ⟨x,rfl⟩ := (cols a j).surjective y
    constructor
    · rintro ⟨t,ht,eq⟩
      obtain rfl := (cols a j).injective eq
      exact (ker_col a D hj _).mpr ht
    · exact fun hx => ⟨x,(ker_col a D hj x).mp hx,rfl⟩)

theorem read_col (a : PermExit1P3C.EvalFamily K n ι L n2) (D : Finset ι) (hj : j ≤ n)
    (x : PermExit1P3C.evalSpace K n a.tagged j) :
    readings (family a) D j hj (cols a j x) = (slots L n2).readEval a D j hj x := by
  funext i
  change read (L i) j hj ((family a).e i j _) = _
  rw [eval_col]; rfl

theorem read_pre (a : PermExit1P3C.EvalFamily K n ι L n2) (D H : Finset ι) (hj : j ≤ n)
    (x : PermExit1P3C.highPre a D j hj) :
    highRead (family a) D H j hj (pre a D hj x) = PermExit1P3C.highEval (slots L n2) a D H j hj x :=
  read_col a H hj x.val

theorem surj (a : PermExit1P3C.EvalFamily K n ι L n2) (h : Function.Surjective (a.π j)) :
    Function.Surjective ((family a).π j) := by
  intro y
  obtain ⟨q,rfl⟩ := (op K n j).surjective y
  obtain ⟨x,rfl⟩ := h q
  exact ⟨_,pi_col a x⟩

variable [DecidableEq ι] (B : PermExit1P3C.HighData K n ι L n2 (slots L n2) p (p+2) rfl he a)

def data : HighData L n2 p (p+2) rfl he (family a) where
  order := order B.order
  split := cuts B.split
  valid := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨B.valid_p.1,surj a B.valid_p.2⟩
    · exact ⟨B.valid_p1.1,surj a B.valid_p1.2⟩
    · exact ⟨B.valid_ell.1,surj a B.valid_ell.2⟩
  π := B.π
  Hlift := (pre a B.split.D1 (by omega : p ≤ n)).toLinearMap.comp B.Hlift
  idem := B.idem
  proj := by
    change range B.π = _
    rw [B.proj]
    ext x
    simp only [Submodule.mem_comap]
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨pre a B.split.D1 _ z,(read_pre a B.split.D1 B.split.high _ z).trans hz⟩
    · rintro ⟨y,hy⟩
      obtain ⟨z,rfl⟩ := (pre a B.split.D1 (by omega : p ≤ n)).surjective y
      exact ⟨z,(read_pre a B.split.D1 B.split.high _ z).symm.trans hy⟩
  sec := by
    apply LinearMap.ext
    intro x
    exact (read_pre a B.split.D1 B.split.high _ (B.Hlift x)).trans (LinearMap.congr_fun B.sec x)
  actPack := actions B.actPack
  recov := by
    intro j hj h
    have r : ∃ R : Tuple L (n-j) →ₗ[K] Hom K n (n-j),
        ∀ x, R (PermExit1P3C.fullTupleMap a j h x) = PermExit1P3C.targetMap a j h x := by
      simp only [mem_insert,mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact B.rec_p
      · exact B.rec_p1
    obtain ⟨R,hr⟩ := r
    refine ⟨R,fun y => ?_⟩
    obtain ⟨x,rfl⟩ := (cols a j).surjective y
    rw [tuple_col,target_col,hr]

theorem loss_le : (data B).loss ≤ PermExit1P3C.highQuadImage (slots L n2) B.split.high p B.π := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.map₂_le.mpr
  intro Q _ x hx
  obtain ⟨q,rfl⟩ := (quadEquiv K n n2).surjective Q
  apply Submodule.subset_span
  refine ⟨q.val,q.property,x,hx,?_⟩
  funext i
  change _ = (rad (L i) (p+2)).mkQ (multAt (L i) n2 p q.val (x i))
  rw [multAt,dite_eq_left (by omega : p+2 ≤ n)]
  rfl

theorem error_le : (data B).err ≤
    PermExit1P3C.highErr (slots L n2) a B.split.D1 B.split.high p (p+2) rfl he B.π := by
  rintro _ ⟨y,⟨⟨hd,ht⟩,hh⟩,rfl⟩
  obtain ⟨x,rfl⟩ := (cols a (p+2)).surjective y
  refine ⟨x,⟨⟨(ker_col a B.split.D1 _ x).mp hd,?_⟩,?_⟩,(tuple_col a _ x).symm⟩
  · exact mem_ker.mpr ((target_col a _ x).symm.trans (mem_ker.mp ht))
  · have e := loss_le B hh
    change readings (family a) B.split.high (p+2) _ (cols a _ x) ∈ _ at e
    rw [read_col] at e
    exact e

end Perm86.Merge
