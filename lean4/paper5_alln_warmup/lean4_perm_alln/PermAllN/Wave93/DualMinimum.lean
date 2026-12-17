module
public import PermAllN.Wave93.ParentMult

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {V P : Type*} [AddCommGroup V] [Module K V] [AddCommGroup P] [Module K P]
    (T : P →ₗ[K] Module.End K V) {a b : ℕ} (u : Fin a → V) (p : Fin b → P)

def contracted : (r : ℕ) → (Fin r → Fin b) → V → V
  := Nat.rec (motive := fun r => (Fin r → Fin b) → V → V)
    (fun _ x => x) (fun _ recFun i x => T (p (i 0)) (recFun (Fin.tail i) x))

theorem contracted_succ (r : ℕ) (i : Fin (r+1) → Fin b) (x : V) :
    contracted T p (r+1) i x = T (p (i 0)) (contracted T p r (Fin.tail i) x) := rfl

theorem dual_injectivity (U : Submodule K V) (hu : Submodule.span K (Set.range u) = U)
    (hp : Submodule.span K (Set.range p) = ⊤) (r : ℕ) (f : Dual K V)
    (hz : ∀ d i, f (contracted T p r i (u d)) = 0) :
    iter T U r ≤ ker f := by
  induction r generalizing f with
  | zero =>
    rw [show iter T U 0 = U from rfl,← hu,Submodule.span_le]
    rintro _ ⟨d,rfl⟩
    exact hz d Fin.elim0
  | succ r ih =>
    rw [iter_add]
    apply iSup_le
    intro z
    rintro _ ⟨x,hx,rfl⟩
    let g : P →ₗ[K] K := f.comp (T.flip x)
    have e : ⊤ ≤ ker g := by
      rw [← hp,Submodule.span_le]
      rintro _ ⟨j,rfl⟩
      apply ih (f.comp (T (p j))) _ hx
      intro d i
      simpa only [contracted_succ,Fin.cons_zero,Fin.tail_cons,comp_apply] using hz d (Fin.cons j i)
    exact e (Submodule.mem_top (x := z))

theorem dual_minimum (U X : Submodule K V) (hu : Submodule.span K (Set.range u) = U)
    (hp : Submodule.span K (Set.range p) = ⊤) (r : ℕ) (hx : iter T U r = X)
    (f : Dual K V) (hf : ¬ X ≤ ker f) :
    ∃ d i, f (contracted T p r i (u d)) ≠ 0 ∧ ∀ e j, f (contracted T p r j (u e)) ≠ 0 →
      toLex (d,toLex i) ≤ toLex (e,toLex j) := by
  classical
  let S := univ.filter (fun z : Fin a × (Fin r → Fin b) =>
    f (contracted T p r z.2 (u z.1)) ≠ 0)
  have hs : S.Nonempty := by
    by_contra he
    apply hf
    rw [← hx]
    apply dual_injectivity T u p U hu hp r f
    intro d i
    exact by_contra fun h => he ⟨(d,i),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨z,hz,hmin⟩ := exists_min_image S (fun w => toLex (w.1,toLex w.2)) hs
  exact ⟨z.1,z.2,(mem_filter.mp hz).2,fun e j he => hmin (e,j) (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

end PermAllN.Wave93
