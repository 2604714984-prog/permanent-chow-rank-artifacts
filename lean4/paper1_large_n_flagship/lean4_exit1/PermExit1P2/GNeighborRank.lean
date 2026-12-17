module

public import PermExit1P2.GBase
public import PermExit1.F3Action

@[expose] public section
noncomputable section
namespace Perm86.P2.Ground
open Finset Module Submodule
open _root_.Perm86.P2.Lex
open PermExit1.F3 (projected project cost)

universe u
variable {K : Type u} [Field K] {n m s q : ℕ} {R P : Flags n}

theorem colsLeProjected (X : Space K m 1) (S : Flags m) :
    dim (cols X S) ≤ dim (projected X S) := by
  let f : X →ₗ[K] projected X S := (project K S).submoduleMap X
  have e : cols X S ≤ LinearMap.range f.dualMap := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(LinearMap.proj (⟨i,hi⟩ : S)).domRestrict (projected X S),rfl⟩
  have h := (Submodule.finrank_mono e).trans (LinearMap.finrank_range_le f.dualMap)
  rw [Subspace.dual_finrank_eq] at h
  unfold dim
  exact_mod_cast h

theorem lossLeDefect (X : Space K m 1) (q : ℕ) :
    (cost X q:ℝ) ≤ avgDefect X q/q := by
  unfold cost avgDefect fixedMean
  push_cast
  rw [card_univ,Fintype.card_fin,div_div, mul_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have e : ∑ A : Word m q, ((q:ℝ)-dim (cols X A.val)) =
      ∑ S ∈ univ.powersetCard q, ((S.card:ℝ)-dim (cols X S)) := by
    apply sum_bij (fun A _ => A.val)
    · exact fun A _ => mem_powersetCard.mpr ⟨subset_univ _,A.property⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun S h => ⟨⟨S,(mem_powersetCard.mp h).2⟩,mem_univ _,rfl⟩
    · exact fun A _ => by rw [A.property]
  rw [← e]
  exact sum_le_sum fun A _ => sub_le_sub_left (colsLeProjected X A.val) _

variable [CharZero K] {n2 : 2 ≤ n} {L : Parent K n} {A : LocalInput (bridge K n) L n2}

theorem slotDirection (f : Module.Dual K (Fin n × Fin n → K)) :
    ∃ x ∈ A.X, ∀ i, site x i = f (L i) := by
  have hn : 1 ≤ n := by omega
  let c := fun g => f (Pi.single g 1)
  let T := PermExit1.phi L 1 hn
  refine ⟨T (PermExit1.firstSymbol c),?_,?_⟩
  · change T _ ∈ (if h : 1 ≤ n then PermExit1.Phi L 1 h else ⊥)
    rw [dite_eq_left hn]
    exact LinearMap.mem_range_self _ _
  intro i
  have h (g : Fin n × Fin n) : site (T (PermExit1.cellOp K g)) i = L i g :=
    PermExit1.slotMap_X L g i
  have v : L i = ∑ g, L i g • Pi.single g (1:K) := by
    ext g
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [v,map_sum]
  rw [← PermExit1.cellOp_sum,map_sum,site,Finset.sum_apply]
  apply sum_congr rfl
  intro g _
  rw [map_smul,Pi.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]
  exact congrArg (· * c g) (h g)

theorem slotContract (A : LocalInput (bridge K n) L n2) (R : Flags n) (i : Fin n)
    (h : L i ∉ slotSpan L R) : ∃ x ∈ A.X, Avoids x R ∧ site x i ≠ 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at h
  push Not at h
  obtain ⟨f,hf,hne⟩ := h
  obtain ⟨x,hx,e⟩ := slotDirection (A:=A) f
  exact ⟨x,hx,fun j hj => (e j).trans ((((slotSpan L R).mem_dualAnnihilator f).mp hf) _ (subset_span ⟨j,hj,rfl⟩)),
    fun z => hne ((e i).symm.trans z)⟩

theorem slotRanks (A : LocalInput (bridge K n) L n2) (laws : ColumnLaws (bridge K n) L) :
    matchesRank L A.X := by
  obtain ⟨M,r⟩ := represent A.X
  intro S
  rw [← r]
  classical
  induction S using Finset.induction_on with
  | empty => simp [slotSpan]
  | @insert i S hi ih =>
    by_cases h : L i ∈ slotSpan L S
    · have k : M i ∈ slotSpan M S := by
        by_contra a
        obtain ⟨x,hx,t,u⟩ := r.direction a
        exact u (Tiny.dependent (A:=A) laws hx t h)
      rw [spanInsert,spanInsert,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h),
        sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr k),ih]
    obtain ⟨x,hx,t,u⟩ := slotContract A S i h
    have g := nullityFree M S i (Tiny.colIndependent r hx t u)
    have d := nullityFree L S i h
    unfold nullity at g d
    linarith

end Perm86.P2.Ground
