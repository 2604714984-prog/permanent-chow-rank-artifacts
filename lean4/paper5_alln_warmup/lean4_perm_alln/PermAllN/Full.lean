module
public import PermAllN.Squares

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

open Block
variable {K : Type*} [Field K] {n : ℕ}

/-- At the low degrees it suffices to test the map into all coordinates. -/
def testMap (q : Sq K (Fin n)) (k : ℕ) : Layer K (Fin n) k →ₗ[K] Sq K (Fin n) :=
  (sqMul q).comp embedLayer

def Good (q : Sq K (Fin n)) : Prop :=
  ∀ k, 2*k+2 ≤ n → Function.Injective (testMap q k)

theorem squares_good_of_grid [CharZero K] {I : Type*} [Fintype I]
    [DecidableEq I] (rule : Grid.BoxRule K I) (H : I → SetN n) (o : I) (ev : ∀ i, i ≠ o → (H i).card % 2 = 0)
    (part : ∀ S : SetN n, ∑ i, (H i ∩ S).card = S.card) :
    Good (Q H K) := by
  classical
  intro k hk
  apply ker_eq_bot.mp
  rw [ker_eq_bot']
  intro x hx
  apply embedLayer_injective
  rw [map_zero]
  exact low H rule o ev part k hk (embedLayer x)
    (fun S hs => by by_contra h; exact hs (embedLayer_ne _ _ h)) hx

theorem squares_good_direct [CharZero K] {I : Type*} [Fintype I]
    (H : I → SetN n) (o : I) (ev : ∀ i, i ≠ o → (H i).card % 2 = 0)
    (part : ∀ S : SetN n, ∑ i, (H i ∩ S).card = S.card) :
    Good (Q H K) := by
  classical
  exact squares_good_of_grid Grid.box H o ev part

def stepMap (q : Sq K (Fin n)) (k : ℕ) : Layer K (Fin n) k →ₗ[K] Layer K (Fin n) (k+2) where
  toFun x S := testMap q k x S.val
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem step_embed (q : Sq K (Fin n)) (hq : ∀ S : SetN n, S.card ≠ 2 → q S = 0)
    (k : ℕ) (x : Layer K (Fin n) k) :
    embedLayer (stepMap q k x) = sqMul q (embedLayer x) := by
  funext S
  by_cases h : S.card = k+2
  · rw [embedLayer_apply, dite_eq_left h]; rfl
  rw [embedLayer_ne _ _ h, sqMul_apply]
  symm
  refine sum_eq_zero fun T ht => ?_
  by_cases he : T.card = 2
  · have := card_sdiff_of_subset (mem_powerset.mp ht)
    have := card_le_card (mem_powerset.mp ht)
    rw [embedLayer_ne _ _ (by omega), mul_zero]
  · rw [hq T he, zero_mul]

theorem pair_rep {k j : ℕ} (h : j+k=n) (f : Dual K (Layer K (Fin n) k)) :
    ∃ y : Layer K (Fin n) j, ∀ x, f x = sqMul (embedLayer y) (embedLayer x) univ := by
  have hj : j ≤ n := by omega
  obtain rfl : k = n-j := by omega
  obtain ⟨e,he⟩ := top_equiv K hj
  obtain ⟨y,rfl⟩ := e.surjective f
  refine ⟨y,fun x => ?_⟩
  rw [← top_eq_mul hj, ← he]
  rfl

theorem pair_detect {k j : ℕ} (h : j+k=n) (y : Layer K (Fin n) j)
    (hy : ∀ x : Layer K (Fin n) k, sqMul (embedLayer y) (embedLayer x) univ = 0) :
    y = 0 := by
  have hj : j ≤ n := by omega
  obtain rfl : k = n-j := by omega
  funext S
  rw [← top_single hj y S, top_eq_mul, hy]; rfl

theorem Good.inj {q : Sq K (Fin n)} (g : Good q)
    (hq : ∀ S : SetN n, S.card ≠ 2 → q S = 0) (k : ℕ) (hk : 2*k+2 ≤ n) :
    Function.Injective (stepMap q k) := by
  intro a b h
  apply g _ hk
  simpa only [testMap, comp_apply, step_embed q hq] using congrArg embedLayer h

theorem Good.surj {q : Sq K (Fin n)} (g : Good q)
    (hq : ∀ S : SetN n, S.card ≠ 2 → q S = 0) (k : ℕ) (hk : n ≤ 2*k+2) :
    Function.Surjective (stepMap q k) := by
  by_cases hn : k+2 ≤ n
  · by_contra h
    rw [← range_eq_top] at h
    obtain ⟨f,hf,hle⟩ := (LinearMap.range (stepMap q k)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr h)
    let j := n-(k+2)
    obtain ⟨y,hy⟩ := pair_rep (j := j) (by unfold j; omega) f
    have h0 : stepMap q j y = 0 := by
      apply pair_detect (k := k) (by unfold j; omega)
      intro x
      have hx : f (stepMap q k x) = 0 := hle ⟨x,rfl⟩
      rw [hy, step_embed q hq] at hx
      rw [step_embed q hq, sqMul_comm q, sqMul_assoc]
      exact hx
    have he : y = 0 := g.inj hq _ (by unfold j; omega) (by rw [h0,map_zero])
    apply hf
    apply LinearMap.ext
    intro x
    simp [hy, he]
  · intro y
    refine ⟨0,?_⟩
    funext S
    have := card_finset_fin_le S.val
    have := S.property
    omega

end PermAllN
