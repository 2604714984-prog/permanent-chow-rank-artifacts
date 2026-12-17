module

public import PermExit1.F4Lines

set_option maxHeartbeats 440000
@[expose] public section
noncomputable section
namespace PermExit1.F4_0
open Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n : ℕ} {ι : Type v}

theorem column_independent (P : Parent K n) (nz : ∀ t, P t ≠ 0) (o : Bool)
    {π : Equiv.Perm (Fin n)} (hp : OneColumn o P π) : LinearIndependent K P := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw t
  obtain ⟨j,rfl⟩ := π.surjective t
  obtain ⟨a,ha⟩ := column_entry o P nz hp j
  have he := congrFun hw (pos o a j)
  rw [Finset.sum_apply,sum_eq_single (π j)] at he
  · exact (mul_eq_zero.mp he).resolve_right ha
  · intro u _ hu
    obtain ⟨k,rfl⟩ := π.surjective u
    rw [Pi.smul_apply,hp _ _ (fun h => hu (congrArg π h)),smul_zero]
  · simp

theorem line_columns {L : ι → Parent K n} {D : Finset ι} (c : LineData L D) (i : D) :
    OneColumn c.o (L i) (c.π i) ∧ ∀ a j, L i (c.π i j) (pos c.o a j) ≠ 0 := by
  have he (j) := (linear K n).injective ((c.slots i j).trans (map_smul _ _ _).symm)
  exact ⟨fun j k h a => by rw [he];simp [h.symm],fun a j => by rw [he];simp [sign_ne]⟩

variable [CharZero K]

theorem line_full (L : ι → Parent K n) (n3 : 3 ≤ n) (D : Finset ι)
    (nz : ∀ i t, L i t ≠ 0) (line : Line L D) : Full L n3 D := by
  obtain ⟨c⟩ := line
  intro t ht
  let i : D := ⟨t,ht⟩
  obtain ⟨hp,hn⟩ := line_columns c i
  refine ⟨column_independent _ (nz t) _ hp,top_unique ?_⟩
  intro x _
  let z : Fin n := ⟨0,by omega⟩
  let π := c.π i
  let P := L t
  have h (S : Sub (Fin n) 2) : Pi.basisFun K _ S ∈ J_i P (by omega) := by
    obtain ⟨b,k,bk,hs⟩ := card_eq_two.mp S.property
    obtain ⟨u,rfl⟩ := π.surjective b
    obtain ⟨v,rfl⟩ := π.surjective k
    let g := pos c.o z u
    let f := pos c.o z v
    let r := P (π u) g * P (π v) f
    have nr : r ≠ 0 := mul_ne_zero (hn z u) (hn z v)
    have one (a l) : P (π a) (pos c.o z l) =
        if a = l then P (π l) (pos c.o z l) else 0 := by
      split
      · subst a;rfl
      · rename_i ne;exact hp a l ne z
    have he : phi P 2 (by omega) (cellPair K g f) = r • Pi.basisFun K _ S := by
      funext T
      obtain ⟨a,b,ab,hT⟩ := card_eq_two.mp T.property
      obtain ⟨j,rfl⟩ := π.surjective a
      obtain ⟨l,rfl⟩ := π.surjective b
      change slotMap P (cellPair K g f).val T.val = _
      rw [hT,cell_read _ _ _ ab,Pi.basisFun_apply,Pi.smul_apply,Pi.single_apply]
      have iff : T = S ↔ (j = u ∧ l = v) ∨ (j = v ∧ l = u) := by
        rw [Subtype.ext_iff,hT,hs]
        have hjl := (π.injective.ne_iff).mp ab
        have huv := (π.injective.ne_iff).mp bk
        constructor
        · intro eq
          have h₁ : π j ∈ ({π u,π v} : Finset (Fin n)) := by rw [← eq];simp
          have h₂ : π l ∈ ({π u,π v} : Finset (Fin n)) := by rw [← eq];simp
          simp at h₁ h₂
          grind
        · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
          · rfl
          · exact pair_comm _ _
      have jl : j ≠ l := fun e => ab (congrArg π e)
      have uv : u ≠ v := fun e => bk (congrArg π e)
      simp only [g,f,one j u,one l v,one l u,one j v,iff,smul_eq_mul]
      unfold r g f
      split_ifs <;> grind
    have hm : r • Pi.basisFun K _ S ∈ J_i P (by omega) :=
      ⟨_,(mem_Ann _ _ _).mpr (axis_ann g f (by unfold g f; cases c.o <;> simp [pos])),he⟩
    exact (Submodule.smul_mem_iff _ nr).mp hm
  rw [← (Pi.basisFun K (Sub (Fin n) 2)).sum_repr x]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (h S)

end PermExit1.F4_0
