module
public import PermAllN.Wave93B.Linked

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

namespace Star
variable {t i j k : Fin n} {B : Face n}

variable {K : Type*} [Field K]
local infixl:70 " ⋄ " => sqMul

variable {U : Submodule K (V K n)} {D : Fin n → Fin n → V K n} {r l : Fin n}

def wall (U : Submodule K (V K n)) (r : Fin n) : Submodule K (V K n) where
  carrier := {x | x ∈ U ∧ ∀ S, r ∉ S → x S=0}
  zero_mem' := ⟨U.zero_mem,fun _ _ => rfl⟩
  add_mem' := fun h k => ⟨U.add_mem h.1 k.1,fun S hs => by simp [h.2 S hs,k.2 S hs]⟩
  smul_mem' := fun c _ h => ⟨U.smul_mem c h.1,fun S hs => by simp [h.2 S hs]⟩

theorem wall_rank {α : Type*} [Fintype α] (S : α → Face n) (v : α → V K n)
    (hv : ∀ a, v a ∈ U) (hs : ∀ a, r ∉ S a) (hn : ∀ a, v a (S a) ≠ 0)
    (hz : ∀ a b, a ≠ b → v a (S b) = 0) :
    Fintype.card α + finrank K (wall U r) ≤ finrank K U := by
  let g : V K n →ₗ[K] (α → K) := LinearMap.pi fun a => LinearMap.proj (S a)
  have h := Six.triangular (fun i => (⟨v i,hv i⟩ : U)) (g.domRestrict U)
    (fun i => (LinearMap.proj (S i)).domRestrict U) (fun _ => 0)
    (fun _ hx i => congrFun hx i) hn
    (fun i j h => .inl (Classical.byContradiction fun e => h (hz _ _ (Ne.symm e))))
  have e := restrict_rank g U
  have hle : wall U r ≤ U ⊓ ker g := fun _ h => ⟨h.1,funext fun a => h.2 _ (hs a)⟩
  exact (Nat.add_le_add h (Submodule.finrank_mono hle)).trans_eq e

def alpha (D : Fin n → Fin n → V K n) (t i j : Fin n) := D i j {t,j}

theorem eval_two (x : V K n) (a b c d : Fin n) (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (x ⋄ E K a b) {c,d,a,b} = x {c,d} := by
  rw [E_dist hab,sqMul_comm,sqMul_unit_apply,ite_eq_left (by simp [insert_subset_iff])]
  congr 1
  ext i
  simp
  grind

set_option maxHeartbeats 1000000 in
theorem alpha_wall (ht : t ∉ B) (hi : i ≠ t) (hr : r ≠ t) (hir : i=r ∨ i ∉ B)
    (hj : j ∈ B) (hk : k ∈ B) (hij : i ≠ j) (hik : i ≠ k)
    (hrj : r ≠ j) (hrk : r ≠ k) (hd : linked B i D U)
    (he : alpha D t i j ≠ alpha D t i k) :
    B.card ≤ finrank K U + 3 - finrank K (wall U r) := by
  have hjk : j ≠ k := by rintro rfl;contradiction
  have hjt : j ≠ t := by grind
  have hkt : k ≠ t := by grind
  let R := ((B.erase j).erase k).erase r
  have haux (l : R) : l.val ∈ B ∧ l.val ≠ i ∧ l.val ≠ j ∧ l.val ≠ k ∧ l.val ≠ r := by
    have h := l.property;simp only [R,mem_erase] at h;grind
  have hcard : B.card ≤ R.card+3 := by
    unfold R
    simp only [card_erase_eq_ite]
    split_ifs <;> omega
  have e := wall_rank (U:=U) (r:=r) (fun l : R => ({t,j,k,l.val} : Face n))
    (fun l => swapD D i j k l.val) (fun l => hd _ hj _ hk _ (haux l).1)
    (fun l => by simp [hr,hrj,hrk,(haux l).2.2.2.2.symm])
    (by
      intro l
      obtain ⟨hl,hli,hlj,hlk,_⟩ := haux l
      have hlt : l.val ≠ t := by grind
      have h₁ : i ∉ ({t,j,k,l.val} : Face n) := by simp [hi,hij,hik,hli.symm]
      unfold swapD
      rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply,no_hit _ (.inl h₁),
        no_hit _ (.inl h₁),add_zero,add_zero,
        eval_two _ k l.val t j hlk.symm hkt hjk.symm hlt hlj,
        show ({t,j,k,l.val} : Face n)={t,k,j,l.val} by rw [insert_comm j k],
        eval_two _ j l.val t k hlj.symm hjt hjk hlt hlk]
      exact sub_ne_zero.mpr he)
    (by
      intro l a hne
      have h₁ : i ∉ ({t,j,k,a.val} : Face n) := by simp [hi,hij,hik,(haux a).2.1.symm]
      obtain ⟨hl,_,hlj,hlk,_⟩ := haux l
      have hlt : l.val ≠ t := by grind
      have h₂ : l.val ∉ ({t,j,k,a.val} : Face n) := by
        simp [hlt,hlj,hlk,show l.val ≠ a.val from fun e => hne (Subtype.ext e)]
      unfold swapD
      rw [Pi.sub_apply,Pi.add_apply,Pi.add_apply,no_hit _ (.inl h₁),no_hit _ (.inl h₁),
        no_hit _ (.inr h₂),no_hit _ (.inr h₂)];simp)
  rw [Fintype.card_coe] at e
  omega

end Star

end PermAllN.Wave93B

