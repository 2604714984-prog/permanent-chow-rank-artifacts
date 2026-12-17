module
public import PermAllN.Joint

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def jointStep (L : I → Parent K n) (q : Op K n 2) (k : ℕ) :
    Ambient K I n k →ₗ[K] Ambient K I n (k+2) where
  toFun x a := stepMap (slotMap (L a) q.val) k (x a)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem jointStep_mul (L : I → Parent K n) (q : Op K n 2) {k : ℕ} (D : Op K n k) :
    jointStep L q k (joint L k D) = joint L (k+2) (mulOp D q) := by
  funext a
  apply embedLayer_injective
  change embedLayer (stepMap _ _ _) = _
  rw [step_embed _ (slotMap_support (L a) q),embed_joint,embed_joint,mulOp_val,slotMap_mul,
    sqMul_comm]

variable [CharZero K] [Fintype I] {w : I → K} {L : I → Parent K n}

theorem steps (h : TrueTable w L) (hl : ∀ a i, L a i ≠ 0) (k : ℕ) :
    (2*k+2 ≤ n → width L k + n.choose (k+2) ^ 2 ≤ width L (k+2)) ∧
    (n < 2*k+2 → width L k + n.choose (k+2) ^ 2 + Fintype.card I * n.choose (k+2) ≤
      width L (k+2) + Fintype.card I * n.choose k) := by
  obtain ⟨q,hq,hg⟩ := common L hl
  let M := jointStep L q k
  have H : width L k + n.choose (k+2) ^ 2 ≤ width L (k+2) + finrank K (ker M) := by
    rw [← polar_rank K]
    apply rank_step (LinearMap.range (joint L k)) M _ _ (true_kernel h _)
    rintro _ ⟨D,rfl⟩
    refine ⟨mulOp D q,?_,(jointStep_mul L q D).symm⟩
    change act (D.val * q.val) (target K n).val = 0
    rw [act_mul,hq,map_zero]
  constructor
  · intro hk
    have hi : Function.Injective M := fun x y he => funext fun a =>
      (hg a).inj (slotMap_support (L a) q) k hk (congrFun he a)
    have hker : ker M = ⊥ := ker_eq_bot.mpr hi
    rw [hker,finrank_bot,Nat.add_zero] at H
    exact H
  · intro hk
    have hs : Function.Surjective M := by
      intro y
      choose x hx using fun a => (hg a).surj (slotMap_support (L a) q) k hk.le (y a)
      exact ⟨x,funext hx⟩
    have he := M.finrank_range_add_finrank_ker
    rw [range_eq_top.mpr hs,finrank_top,ambient_dim,ambient_dim] at he
    omega

theorem reduced_bound (hn : 2 ≤ n) (h : TrueTable w L) (hl : ∀ a i, L a i ≠ 0) :
    Dn n ≤ Fintype.card I := by
  have hb (e) (he : e ≤ n) := telescope n (Fintype.card I) e (width L)
    (width_lower h e) (steps h hl) (width_cap L) he
  exact max_le (hb 0 (by omega)) (hb 1 (by omega))

theorem bound_table (hn : 2 ≤ n) (h : TrueTable w L) : Dn n ≤ Fintype.card I := by
  obtain ⟨s,hs,he⟩ := delete_zero w L
  have ht : TrueTable (fun a : s => w a) (fun a : s => L a) := he.trans h
  have hh := reduced_bound hn ht (fun a => ((hs a).mp a.property).2)
  rw [Fintype.card_coe] at hh
  exact hh.trans (card_le_univ _)

/-- Ordinary exact products. The only table constraint is multivariate polynomial equality. -/
theorem ChowRank_ge_Dn {K : Type*} [Field K] [CharZero K] {n m : ℕ} (hn : 2 ≤ n)
    (T : Table K n m) (h : TrueTable T.w T.L) : Dn n ≤ m := by
  simpa using bound_table hn h

end PermAllN
