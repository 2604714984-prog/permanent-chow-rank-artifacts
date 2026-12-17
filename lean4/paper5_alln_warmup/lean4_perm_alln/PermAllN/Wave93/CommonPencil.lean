module
public import PermAllN.Wave93.PencilLifting
public import PermAllN.Wave93.DoubleArrow

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

abbrev Total (K I : Type*) (n : ℕ) := I → Sq K (Fin n)

def pack (K I : Type*) [Field K] (n j : ℕ) : Ambient K I n j →ₗ[K] Total K I n where
  toFun x i := embedLayer (x i)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

theorem pack_inj {j : ℕ} : Function.Injective (pack K I n j) :=
  fun _ _ h => funext fun i => embedLayer_injective (congrFun h i)

def action (L : I → Parent K n) : J K n 2 →ₗ[K] Module.End K (Total K I n) :=
  LinearMap.mk₂ K (fun q x i => sqMul (slotMap (L i) q.val.val) (x i))
    (by intros; funext; simp) (by intros; funext; simp)
    (by intros; funext; simp) (by intros; funext; simp)

theorem action_comm (L : I → Parent K n) (a b : J K n 2) :
    Commute (action L a) (action L b) := by
  apply LinearMap.ext
  intro x
  funext i
  change sqMul _ (sqMul _ (x i)) = sqMul _ (sqMul _ (x i))
  rw [← sqMul_assoc,← sqMul_assoc,sqMul_comm (slotMap (L i) a.val.val)]

theorem action_step (L : I → Parent K n) (q : J K n 2) {j : ℕ} (x : Ambient K I n j) :
    action L q (pack K I n j x) = pack K I n (j+2) (jointStep L q.val j x) :=
  funext fun i => (step_embed _ (slotMap_support (L i) q.val) j (x i)).symm

abbrev E (K I : Type*) [Field K] (n j : ℕ) := LinearMap.range (pack K I n j)
abbrev root (L : I → Parent K n) (j : ℕ) := (M L j).map (pack K I n j)
abbrev pencil (L : I → Parent K n) (j : ℕ) := brush (P := ↥(J K n 2)) (action L) (E K I n j) (root L (j+2))
abbrev liftSpace (L : I → Parent K n) (q : J K n 2) (j : ℕ) :=
  pre (P := ↥(J K n 2)) (action L) (E K I n j) (root L (j+2)) q

/-- Start at the actual image of J in degree j+2. Every further factor is
a physical member of J₂. No products of separately chosen parents occur. -/
def filtration (L : I → Parent K n) (j : ℕ) : ℕ → Submodule K (Total K I n)
  | 0 => (W L j).map (pack K I n j)
  | s+1 => iter (P := ↥(J K n 2)) (action L) (root L (j+2)) s

def flag (L : I → Parent K n) (q : J K n 2) (j s : ℕ) :=
  E K I n j ⊓ (filtration L j s).comap (action L q ^ s)

variable [CharZero K] [Fintype I]

set_option maxHeartbeats 200000 in
theorem physical_GP_plus (L : I → Parent K n) (q : J K n 2) (j : ℕ)
    (hp : ∀ r, rk (pencil L j r) ≤ rk (pencil L j q)) (s : ℕ) :
    iter (P := ↥(J K n 2)) (action L) (liftSpace L q j) (s+1) ≤
    filtration L j (s+1) ⊔ (flag L q j (s+2)).map (action L q ^ (s+1)) := by
  unfold flag
  rw [filtration,filtration]
  unfold pencil at hp
  unfold liftSpace
  have a := GP_plus (P := ↥(J K n 2)) (action L) (action_comm L) (E K I n j) (root L (j+2)) q
  have b := a hp s
  exact b

omit [CharZero K] in
theorem max_inj {V Z : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup Z] [Module K Z] {f g : V →ₗ[K] Z} (hi : Function.Injective f)
    (hr : rk f ≤ rk g) : Function.Injective g := by
  unfold rk at hr
  rw [finrank_range_of_inj hi] at hr
  have h := g.finrank_range_add_finrank_ker
  exact ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))

omit [CharZero K] [Fintype I] in
theorem zero_test (L : I → Parent K n) (q : J K n 2) (j : ℕ) :
    Function.Injective (brush (P := ↥(J K n 2)) (action L) (E K I n j) ⊥ q) ↔
      Function.Injective (jointStep L q.val j) := by
  rw [injective_iff_map_eq_zero,injective_iff_map_eq_zero]
  constructor
  · intro h x hx
    have he := h ⟨pack K I n j x,⟨x,rfl⟩⟩ ((brush_zero _ _ _ _ _).mpr (by
      change action L q (pack K I n j x) = 0
      rw [action_step,hx,map_zero]))
    exact pack_inj ((congrArg Subtype.val he).trans (map_zero _).symm)
  · rintro h ⟨_,⟨x,rfl⟩⟩ hx
    have he := (brush_zero _ _ _ _ _).mp hx
    change action L q (pack K I n j x) = 0 at he
    rw [action_step] at he
    have hz := h x (pack_inj (he.trans (map_zero _).symm))
    exact Subtype.ext (by change pack K I n j x = 0; rw [hz,map_zero])

set_option maxHeartbeats 200000 in
theorem common_pencil (L : I → Parent K n) (hl : ∀ i b, L i b ≠ 0) :
    ∃ q : J K n 2, (∀ j ≤ n, ∀ r, rk (pencil L j r) ≤ rk (pencil L j q)) ∧
      (∀ i, Good (slotMap (L i) q.val.val)) ∧
      ∀ j ≤ n, ∀ s, iter (P := ↥(J K n 2)) (action L) (liftSpace L q j) (s+1) ≤
        filtration L j (s+1) ⊔ (flag L q j (s+2)).map (action L q ^ (s+1)) := by
  classical
  let B := fun p : ℕ × Bool => if p.2 then root L (p.1+2) else ⊥
  let S := Finset.range (n+1) ×ˢ (univ : Finset Bool)
  obtain ⟨q,hq⟩ := simultaneous (P := ↥(J K n 2)) (fun p : ℕ × Bool =>
    brush (P := ↥(J K n 2)) (action L) (E K I n p.1) (B p)) S
  have hp (j) (hj : j ≤ n) (r) : rk (pencil L j r) ≤ rk (pencil L j q) :=
    hq (j,true) (by simp [S,hj]) r
  refine ⟨q,hp,?_,fun j hj => physical_GP_plus L q j (hp j hj)⟩
  obtain ⟨r,hr,hg⟩ := common L hl
  let a : J K n 2 := ⟨r,hr⟩
  intro i j hj x y he
  have hi : Function.Injective (jointStep L a.val j) := fun _ _ h => funext fun k =>
    (hg k).inj (slotMap_support (L k) r) j hj (congrFun h k)
  have hi' := (zero_test L q j).mp (max_inj ((zero_test L a j).mpr hi)
    (hq (j,false) (by simp [S]; omega) a))
  have eq : jointStep L q.val j (Pi.single i x) = jointStep L q.val j (Pi.single i y) := by
    funext k
    change stepMap _ _ _ = stepMap _ _ _
    by_cases h : k = i
    · subst k
      rw [Pi.single_eq_same,Pi.single_eq_same]
      exact funext fun u => congrFun he u.val
    rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h]
  simpa using congrFun (hi' eq) i

end PermAllN.Wave93
