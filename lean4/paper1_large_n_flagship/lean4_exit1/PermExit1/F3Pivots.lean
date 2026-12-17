module

public import PermExit1.F3Shadow
public import PermExit1.F3Greedy

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Board MvPolynomial

variable {K : Type*} [Field K] {n j b : ℕ}

section Pivots
variable {I V : Type*} [Fintype I] [AddCommMonoid V] [Module K V] [Module.Finite K V]

def evalAt (e : I → Dual K V) (S : Finset I) : V →ₗ[K] (S → K) :=
  LinearMap.pi fun i ↦ e i.val

theorem pivots (e : I → Dual K V) (h : ∀ x, (∀ i, e i x = 0) → x = 0) :
    ∃ S : Finset I, S.card = finrank K V ∧ Function.Bijective (evalAt e S) := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  obtain ⟨S,_,hi,he⟩ := selectLevels (K := K) e (fun _ ↦ 1) univ
  have hv := he 0
  simp only [zero_lt_one, filter_true] at hv
  have inj : Function.Injective (evalAt e S) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply h
    intro i
    have hm : e i ∈ colSpan K e S := by
      rw [hv]
      exact Submodule.subset_span ⟨i,mem_univ _,rfl⟩
    generalize e i = f at hm ⊢
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a,ha,rfl⟩ := hy
      exact congrFun hx ⟨a,ha⟩
    | zero => rfl
    | add _ _ _ _ a b => rw [LinearMap.add_apply,a,b,add_zero]
    | smul _ _ _ a => rw [LinearMap.smul_apply,a,smul_zero]
  have h1 := Submodule.finrank_le (colSpan K e S)
  rw [independentSize hi, Subspace.dual_finrank_eq] at h1
  have h2 := finrank_le_finrank_of_injective inj
  rw [finrank_pi,Fintype.card_coe] at h2
  refine ⟨S,le_antisymm h1 h2,inj,?_⟩
  apply (injective_iff_surjective_of_finrank_eq_finrank _).mp inj
  rw [finrank_pi,Fintype.card_coe,le_antisymm h1 h2]

omit [Fintype I] in
theorem pivotLower {W : Type*} [AddCommMonoid W] [Module K W]
    (e : I → Dual K V) (S : Finset I) (hs : Function.Surjective (evalAt e S))
    (P : I → Prop) [DecidablePred P] (f : V →ₗ[K] W)
    (h : ∀ x, f x = 0 → ∀ i, P i → e i x = 0) :
    (S.filter P).card ≤ finrank K (range f) := by
  classical
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  let T := S.filter P
  have sur : Function.Surjective (evalAt e T) := by
    intro v
    obtain ⟨x,hx⟩ := hs (fun i ↦ if hi : i.val ∈ T then v ⟨_,hi⟩ else 0)
    refine ⟨x,?_⟩
    funext i
    have he := congrFun hx ⟨i.val,(mem_filter.mp i.property).1⟩
    exact he.trans (dite_eq_left i.property)
  have hk : ker f ≤ ker (evalAt e T) := by
    intro x hx
    apply mem_ker.mpr
    funext i
    exact h x (mem_ker.mp hx) i.val (mem_filter.mp i.property).2
  have h1 := (evalAt e T).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_pi,Fintype.card_coe] at h1
  have h2 := Submodule.finrank_mono hk
  let : AddCommGroup W := Module.addCommMonoidToAddCommGroup K
  have h3 := f.finrank_range_add_finrank_ker
  change T.card ≤ finrank K (range f)
  omega

end Pivots

def boardEval (S : Submodule K (Hom K n j)) (t : At n j) : Dual K S :=
  ((test (opposite (forget t))).comp (homogeneousSubmodule (Cell n) K j).subtype).domRestrict S

variable [CharZero K]

theorem boardPivots (hj : j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hj)) :
    ∃ I : Finset (At n j), I.card = finrank K S ∧ Function.Bijective (evalAt (boardEval S) I) := by
  apply pivots
  intro x hx
  have hm : x.val.val ∈ range (polar K n (n-j)) := by
    obtain ⟨a,ha⟩ := hs x.property
    exact ⟨a,congrArg Subtype.val ha⟩
  have he : (⟨x.val.val,hm⟩ : range (polar K n (n-j))) = 0 := by
    apply (coords K n (n-j)).injective
    rw [map_zero]
    funext t
    obtain ⟨s,rfl⟩ := (Equiv.prodCongr (complement hj) (complement hj)).surjective t
    exact hx s
  have hh : x.val.val = 0 := congrArg (fun y : range (polar K n (n-j)) ↦ y.val) he
  exact Subtype.ext (Subtype.ext hh)

def below (B : At n b) (T : At n j) : Prop :=
  B.1.val ⊆ T.1.val ∧ B.2.val ⊆ T.2.val

instance belowDec (B : At n b) (T : At n j) : Decidable (below B T) := by
  unfold below; infer_instance

def matchDiff (S : Submodule K (Hom K n j)) (B : At n b) : S →ₗ[K] Poly K n :=
  ((act (monomial (graph (forget B)) 1)).comp
    (homogeneousSubmodule (Cell n) K j).subtype).domRestrict S

theorem boardDetect (hj : j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hj)) (B : At n b)
    (x : S) (hz : matchDiff S B x = 0) (T : At n j) (ht : below B T) : boardEval S T x = 0 := by
  let D : Data n := ⟨(T.1.val \ B.1.val,T.2.val \ B.2.val),by
    simp only [card_sdiff_of_subset ht.1,card_sdiff_of_subset ht.2,T.1.property,T.2.property,
      B.1.property,B.2.property]⟩
  have he : act (monomial (graph (opposite (opposite (forget T)))) 1) (target K n).val =
      act (monomial (graph D + graph (forget B)) 1) (target K n).val := by
    have ha := ht.1
    have hb := ht.2
    apply action_eq <;> funext i <;>
      simp only [rows_add,cols_add,rows_graph,cols_graph,D,opposite,forget,compl_compl,mem_sdiff] <;>
      grind
  have eq : act (monomial (graph (opposite (opposite (forget T)))) 1) x.val.val =
      act (monomial (graph D + graph (forget B)) 1) x.val.val := by
    obtain ⟨a,ha⟩ := hs x.property
    rw [← ha,polarMap_val,← act_mul,← act_mul,mul_comm _ a.val,
      mul_comm _ a.val,act_mul,act_mul,he]
  change lcoeff K 0 (act (monomial (graph (opposite (opposite (forget T)))) 1) x.val.val) = 0
  change act (monomial (graph (forget B)) 1) x.val.val = 0 at hz
  rw [eq,← one_mul (1:K),← monomial_mul_monomial,act_mul,hz,map_zero,map_zero]

omit [CharZero K] in
theorem countBoards (b : ℕ) (T : At n j) :
    (univ.filter fun B : At n b ↦ below B T).card = (j.choose b)^2 := by
  have e : (univ.filter fun B : At n b ↦ below B T) =
      (univ.filter fun A : Sub (Fin n) b ↦ A.val ⊆ T.1.val) ×ˢ
      (univ.filter fun A : Sub (Fin n) b ↦ A.val ⊆ T.2.val) := by
    ext t
    rw [mem_filter,mem_product,mem_filter,mem_filter]
    simp only [mem_univ,true_and,below]
  rw [e,card_product,countBelow,countBelow,T.1.property,T.2.property,sq]

theorem boardAverage (hb : b ≤ j ∧ j ≤ n) (S : Submodule K (Hom K n j))
    (hs : S ≤ range (polarMap (target K n) j hb.2)) :
    finrank K S * (j.choose b)^2 ≤ ∑ B : At n b, finrank K (range (matchDiff S B)) := by
  obtain ⟨I,hi,_,hsur⟩ := boardPivots hb.2 S hs
  have h := sum_le_sum (s := univ) (fun (B : At n b) _ ↦
    pivotLower (boardEval S) I hsur (below B) (matchDiff S B) (boardDetect hb.2 S hs B))
  simp only [card_filter] at h
  rw [sum_comm] at h
  have he (T : At n j) : (∑ B : At n b, if below B T then 1 else 0) = (j.choose b)^2 := by
    rw [← card_filter,countBoards]
  simp_rw [he] at h
  rwa [sum_const,smul_eq_mul,hi] at h

end PermExit1.F3
