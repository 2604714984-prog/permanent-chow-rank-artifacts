module
public import PermR107Core.BudgetPairing
public import PermR107Core.BudgetArms
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section
namespace PermR107Core.Table
open Module LinearMap Finset
variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F] {m : ℕ}

def flag (W : Submodule K (Fin m → E)) (k : ℕ) : Submodule K (Fin m → E) where
  carrier := {x | x ∈ W ∧ ∀ i : Fin m, i.val < k → x i = 0}
  zero_mem' := ⟨W.zero_mem, fun _ _ => rfl⟩
  add_mem' := fun {x y} hx hy =>
    ⟨W.add_mem hx.1 hy.1, fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩
  smul_mem' := fun c x hx =>
    ⟨W.smul_mem c hx.1, fun i hi => by simp [hx.2 i hi]⟩

def inc (W : Submodule K (Fin m → E)) (i : Fin m) : Submodule K E :=
  (flag W i.val).map (proj i)

def imageAt (W : Submodule K (Fin m → E)) (i : Fin m) := W.map (proj i)

theorem inc_le_image (W : Submodule K (Fin m → E)) (i : Fin m) :
    inc W i ≤ imageAt W i :=
  Submodule.map_mono (show flag W i.val ≤ W from fun _ h => h.1)

theorem next_flag (W : Submodule K (Fin m → E)) (i : Fin m) :
    flag W (i.val+1) = flag W i.val ⊓ ker (proj i) := by
  ext x
  change (_ ∧ ∀ j : Fin m, j.val < i.val+1 → x j = 0) ↔
    (_ ∧ ∀ j : Fin m, j.val < i.val → x j = 0) ∧ x i = 0
  constructor
  · exact fun h => ⟨⟨h.1, fun j hj => h.2 j (by omega)⟩, h.2 i (by omega)⟩
  · rintro ⟨⟨h,h'⟩,hi⟩
    refine ⟨h, fun j hj => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|he
    · exact h' j hlt
    · exact Fin.ext he ▸ hi

theorem rank_map_inj (f : E →ₗ[K] F) (U : Submodule K E) (hf : Function.Injective f) :
    finrank K (U.map f) = finrank K U := by
  have h := finrank_range_of_inj (f := f.comp U.subtype) (hf.comp U.subtype_injective)
  rwa [range_comp, Submodule.range_subtype] at h

theorem rank_flag [FiniteDimensional K E] (W : Submodule K (Fin m → E)) (i : Fin m) :
    finrank K (inc W i) + finrank K (flag W (i.val+1)) = finrank K (flag W i.val) := by
  let U := flag W i.val
  let f := (proj (R := K) (φ := fun _ : Fin m => E) i).comp U.subtype
  have h := f.finrank_range_add_finrank_ker
  rw [← rank_map_inj U.subtype (ker f) U.subtype_injective] at h
  unfold f at h
  rw [range_comp, Submodule.range_subtype, ker_comp, Submodule.map_comap_subtype] at h
  rw [next_flag]
  exact h

theorem telescope (f : ℕ → ℝ) (m : ℕ) :
    ∑ i : Fin m, (f i.val - f (i.val+1)) = f 0 - f m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

/-- Elimination with a fixed parent order, including dependent projections. -/
theorem eliminate [FiniteDimensional K E] (W : Submodule K (Fin m → E)) :
    ∑ i, (finrank K (inc W i) : ℝ) = finrank K W := by
  have h₀ : flag W 0 = W := by ext; simp [flag]
  have hm : flag W m = ⊥ := by
    apply eq_bot_iff.mpr
    exact fun x hx => show x = 0 from funext fun i => hx.2 i i.isLt
  have h (i : Fin m) : (finrank K (inc W i) : ℝ) =
      finrank K (flag W i.val) - (finrank K (flag W (i.val+1)) : ℝ) :=
    eq_sub_iff_add_eq.mpr (by exact_mod_cast rank_flag W i)
  simp_rw [h]
  rw [telescope (fun k => (finrank K (flag W k) : ℝ)), h₀, hm, finrank_bot]
  simp

/-- Products with the whole family of joint quadrics. -/
def products (A : Set (Fin m → (E →ₗ[K] F))) (W : Submodule K (Fin m → E)) (i : Fin m) :=
  ⨆ q : A, (inc W i).map (q.val i)

theorem products_le (A : Set (Fin m → (E →ₗ[K] F)))
    (W : Submodule K (Fin m → E)) (N : Submodule K (Fin m → F))
    (ha : ∀ q ∈ A, ∀ x ∈ W, (fun i => q i (x i)) ∈ N) (i : Fin m) :
    products A W i ≤ inc N i := by
  apply iSup_le
  intro q
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨fun j => q.val j (x j), ⟨ha q.val q.property x hx.1, ?_⟩, rfl⟩
  intro j hj
  change q.val j (x j) = 0
  rw [hx.2 j hj, map_zero]

theorem products_rank [FiniteDimensional K F] (A : Set (Fin m → (E →ₗ[K] F)))
    (W : Submodule K (Fin m → E))
    (hi : ∃ q ∈ A, ∀ i, Function.Injective (q i)) (i : Fin m) :
    finrank K (inc W i) ≤ finrank K (products A W i) := by
  obtain ⟨q,hq,hin⟩ := hi
  rw [← rank_map_inj _ (inc W i) (hin i)]
  exact Submodule.finrank_mono
    (le_iSup (fun q : A => (inc W i).map (q.val i)) (⟨q,hq⟩ : A))

def project (W : Submodule K (Fin m → E)) : W →ₗ[K] (∀ i, imageAt W i) :=
  LinearMap.pi (fun i => (proj i).submoduleMap W)

theorem project_inj (W : Submodule K (Fin m → E)) : Function.Injective (project W) :=
  fun _ _ h => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

def pull (p : Fin m → E →ₗ[K] Dual K F) (W : Submodule K (Fin m → E))
    (T : Submodule K (Fin m → F)) := T.subtype.dualMap.comp ((sumPairing p).comp W.subtype)

def singlePair (p : Fin m → E →ₗ[K] Dual K F) (W : Submodule K (Fin m → E))
    (T : Submodule K (Fin m → F)) (i : Fin m) :=
  (imageAt T i).subtype.dualMap.comp ((p i).comp (imageAt W i).subtype)

def price (p : Fin m → E →ₗ[K] Dual K F) (W : Submodule K (Fin m → E))
    (T : Submodule K (Fin m → F)) (i : Fin m) : ℕ :=
  finrank K (imageAt W i) + finrank K (imageAt T i) -
    finrank K (LinearMap.range (singlePair p W T i))

variable [FiniteDimensional K E] [FiniteDimensional K F]

theorem actual_endpoint (p : Fin m → E →ₗ[K] Dual K F)
    (W : Submodule K (Fin m → E)) (T : Submodule K (Fin m → F)) :
    finrank K W + finrank K T ≤ finrank K (LinearMap.range (pull p W T)) +
      ∑ i, price p W T i := by
  exact endpoint_from_pullback (singlePair p W T) (project W) (project T)
    (project_inj W) (project_inj T) (d := finrank K (LinearMap.range (pull p W T))) rfl

theorem actual_endprice (p : Fin m → E →ₗ[K] Dual K F)
    (W : Submodule K (Fin m → E)) (T : Submodule K (Fin m → F)) (i : Fin m)
    {C : ℕ} (hc : 0 < C) (he : finrank K E = C) (hf : finrank K F = C)
    (hp : finrank K (LinearMap.range (p i)) = C) :
    (price p W T i : ℝ) / C ≤ min 1
      (((finrank K (imageAt W i) : ℝ) + finrank K (imageAt T i)) / C) :=
  endprice (p i) _ _ (imageAt W i).subtype_injective (imageAt T i).subtype_injective
    hc he hf hp

def nullLayer (p : Fin m → E →ₗ[K] Dual K F) (W : Submodule K (Fin m → E))
    (T : Submodule K (Fin m → F)) := (ker (pull p W T)).map W.subtype

omit [FiniteDimensional K F] in
theorem null_rank (p : Fin m → E →ₗ[K] Dual K F)
    (W : Submodule K (Fin m → E)) (T : Submodule K (Fin m → F)) :
    finrank K (LinearMap.range (pull p W T)) + finrank K (nullLayer p W T) = finrank K W := by
  rw [nullLayer, rank_map_inj _ _ W.subtype_injective]
  exact (pull p W T).finrank_range_add_finrank_ker

/-- The field-level version of (masterA). The rank hypothesis is the apolar
pairing rank, the ideal hypothesis is on joint vectors, and injectivity is
on the ambient slots. All increments and both prices are derived here. -/
theorem table_budget {D : ℕ → Type*} [∀ j, AddCommGroup (D j)] [∀ j, Module K (D j)]
    [∀ j, FiniteDimensional K (D j)] {n s : ℕ} (hn : 2 ≤ n) (hs : s = n / 2)
    (w : ℕ → ℝ) (hw : ∀ j ≤ n, 0 ≤ w j ∧ w j ≤ 1)
    (hsym : ∀ j ≤ n, w (n-j) = w j) (h₀ : w s = 1) (h₁ : w (s+1) = 1)
    (W : ∀ j, Submodule K (Fin m → D j))
    (p : ∀ j, Fin m → D j →ₗ[K] Dual K (D (n-j)))
    (A : ∀ j, Set (Fin m → (D j →ₗ[K] D (j+2))))
    (hr : ∀ j ≤ n, finrank K (LinearMap.range (pull (p j) (W j) (W (n-j)))) =
      (n.choose j) ^ 2)
    (hi : ∀ j < s, ∃ q ∈ A j, ∀ i, Function.Injective (q i))
    (ha : ∀ j < s, ∀ q ∈ A j, ∀ x ∈ W j, (fun i => q i (x i)) ∈
      nullLayer (p (j+2)) (W (j+2)) (W (n-(j+2)))) :
    let V := fun i j => (finrank K (inc (W j) i) : ℝ)
    let Y := fun i j => (finrank K (products (A j) (W j) i) : ℝ)
    let P := fun i j => (price (p j) (W j) (W (n-j)) i : ℝ) / layerSize n j
    (2:ℝ)^(n-1) * weightMass n w ≤
      ∑ i, ((P i s + P i (s+1)) / 2 + ∑ j ∈ Finset.range s, arrowPay n w (V i) (Y i) j) := by
  intro V Y P
  let N := fun i j => (finrank K (inc (nullLayer (p j) (W j) (W (n-j))) i) : ℝ)
  let B := fun i j => (price (p j) (W j) (W (n-j)) i : ℝ)
  apply master_weighted_budget_dimensions hn hs w hw hsym h₀ h₁ V N Y B
  · exact fun _ _ => Nat.cast_nonneg _
  · exact fun _ _ => Nat.cast_nonneg _
  · intro j hj
    unfold V N layerSize
    rw [eliminate, eliminate, sub_eq_iff_eq_add]
    have h := null_rank (p j) (W j) (W (n-j))
    rw [hr j hj] at h
    exact_mod_cast h.symm
  · intro i j hj
    exact Nat.cast_le.mpr (Submodule.finrank_mono (products_le (A j) (W j) _ (ha j hj) i))
  · intro i j hj
    exact Nat.cast_le.mpr (products_rank (A j) (W j) (hi j hj) i)
  · intro j hj
    unfold V B layerSize
    rw [eliminate, eliminate]
    have h := actual_endpoint (p j) (W j) (W (n-j))
    rw [hr j (by omega)] at h
    exact_mod_cast h

end PermR107Core.Table

namespace PermR107Core.Table
open Module LinearMap Finset
noncomputable section
variable {K : Type*} [Field K] {n j : ℕ}

abbrev Slot (n j : ℕ) := ↥((univ : Finset (Fin n)).powersetCard j)
abbrev Layer (K : Type*) (n j : ℕ) := Slot n j → K

def opposite (i : Slot n j) : Slot n (n-j) :=
  ⟨i.valᶜ, mem_powersetCard.mpr ⟨subset_univ _, by
    rw [card_compl, Fintype.card_fin, (mem_powersetCard.mp i.property).2]⟩⟩

theorem opposite_injective : Function.Injective (opposite (n := n) (j := j)) := by
  intro a b h
  exact Subtype.ext (compl_injective (congrArg Subtype.val h))

/-- Weighted coefficient at the full set in a product of two square-free
layers. Complements are taken on indexed slots, even for repeated factors. -/
def topPair (n j : ℕ) (c : K) : Layer K n j →ₗ[K] Dual K (Layer K n (n-j)) where
  toFun x := {
    toFun := fun y => ∑ i, c * x i * y (opposite i)
    map_add' := by intros; simp [mul_add, sum_add_distrib]
    map_smul' := by intros; simp [mul_left_comm, mul_sum] }
  map_add' := by intros; ext; simp [mul_add, add_mul, sum_add_distrib]
  map_smul' := by intros; ext; simp [mul_sum, mul_left_comm, mul_assoc]

theorem layer_dim (K : Type*) [Field K] (n j : ℕ) :
    finrank K (Layer K n j) = n.choose j := by
  unfold Layer Slot
  rw [finrank_pi, Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

theorem topPair_rank (n j : ℕ) {c : K} (hc : c ≠ 0) :
    finrank K (LinearMap.range (topPair n j c)) = n.choose j := by
  classical
  have hi : Function.Injective (topPair n j c) := by
    rw [← ker_eq_bot]
    apply eq_bot_iff.mpr
    intro x hx
    rw [mem_ker] at hx
    change x = 0
    funext i
    have h := LinearMap.congr_fun hx (Pi.single (opposite i) 1)
    change (∑ k, c * x k * (Pi.single (opposite i) 1 : Layer K n (n-j)) (opposite k)) = 0 at h
    rw [sum_eq_single i] at h
    · simpa [hc] using h
    · intro k _ hk
      rw [Pi.single_eq_of_ne (opposite_injective.ne hk), mul_zero]
    · simp
  rw [finrank_range_of_inj hi, layer_dim]

end
end PermR107Core.Table
