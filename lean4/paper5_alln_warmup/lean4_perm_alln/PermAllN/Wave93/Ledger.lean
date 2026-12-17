module
public import PermAllN.Wave93.Readout

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

open MvPolynomial
variable [Fintype I] {w : I → K} {L : I → Parent K n}

def pairing (w : I → K) {k : ℕ} (hk : k ≤ n) :
    Ambient K I n k →ₗ[K] Dual K (Ambient K I n (n-k)) :=
  LinearMap.mk₂ K (fun x y => ∑ i, w i * PermExit1.top hk (x i) (y i))
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_left_comm])
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_left_comm])

theorem pairing_inj (hw : ∀ i, w i ≠ 0) {k : ℕ} (hk : k ≤ n) :
    Function.Injective (pairing w hk) := by
  classical
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  funext i
  apply pair_detect (k := n-k) (by omega)
  intro y
  have he := LinearMap.congr_fun hx (Pi.single i y)
  change ∑ a, w a * PermExit1.top hk (x a) ((Pi.single i y : Ambient K I n (n-k)) a) = 0 at he
  rw [Fintype.sum_eq_single i,Pi.single_eq_same,top_eq_mul] at he
  · exact (mul_eq_zero.mp he).resolve_left (hw i)
  · intro j h
    simp [Pi.single_eq_of_ne h]

theorem orthogonal (h : TrueTable w L) {k : ℕ} (hk : k ≤ n) :
    (M L k).map (pairing w hk) ≤ (W L (n-k)).dualAnnihilator := by
  rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
  apply ((W L (n-k)).mem_dualAnnihilator _).mpr
  rintro _ ⟨E,rfl⟩
  have hz : act D.val.val (target K n).val = 0 := D.property
  have he : constantCoeff (act (E.val * D.val.val) (target K n).val) = 0 := by
    rw [act_mul,hz,map_zero,map_zero]
  rw [mul_comm, ← show PermExit1.eval w L = target K n from h] at he
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    constantCoeff_smul,smul_eq_mul] at he
  change ∑ i, w i * PermExit1.top hk (joint L k D.val i) (joint L (n-k) E i) = 0
  simp only [top_eq_mul, embed_joint, ← slotMap_mul]
  exact he

variable [CharZero K]

theorem complementary (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) {k l : ℕ} (hk : k+l=n) :
    width L k + width L l ≤ Fintype.card I * n.choose k + n.choose k ^ 2 := by
  have hkn : k ≤ n := by omega
  obtain rfl : l = n-k := by omega
  have hh := Submodule.finrank_mono (orthogonal h hkn)
  have hin : Function.Injective ((pairing w hkn).domRestrict (M L k)) :=
    fun _ _ eq => Subtype.ext (pairing_inj hw hkn eq)
  rw [← range_domRestrict,finrank_range_of_inj hin] at hh
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq (W L (n-k))
  rw [ambient_dim,Nat.choose_symm hkn] at he
  have ht : finrank K (M L k) + n.choose k ^ 2 = width L k := true_width h k
  change width L (n-k) + _ = _ at he
  omega

theorem start_width (h : TrueTable w L) (k : ℕ) (hk : k ≤ 1) :
    width L k = n.choose k ^ 2 := by
  apply le_antisymm _ (width_lower h k)
  apply (finrank_range_le _).trans
  interval_cases k
  · let f := (lcoeff K (0 : Idx n)).domRestrict (opSpace K n 0)
    have hi : Function.Injective f := by
      apply (injective_iff_map_eq_zero f).mpr
      intro p hp
      apply Subtype.ext
      apply MvPolynomial.ext
      intro a
      change p.val.coeff a = (0:K)
      by_cases ha : a.degree = 0
      · rw [(Finsupp.degree_eq_zero_iff a).mp ha]
        exact hp
      exact IsHomogeneous.coeff_eq_zero p.property ha
    simpa using finrank_le_finrank_of_injective hi
  · change finrank K (Hom K n 1) ≤ _
    rw [← (linear K n).finrank_eq,finrank_pi]
    simp [Cell,pow_two]

def arm (f : ℕ → ℕ) : ℕ → ℕ
  := Nat.twoStepInduction (motive := fun _ => ℕ) (f 0) (f 1) (fun j a _ => a + f (j+2))

theorem arm_zero (f : ℕ → ℕ) : arm f 0 = f 0 := rfl
theorem arm_one (f : ℕ → ℕ) : arm f 1 = f 1 := rfl
theorem arm_add (f : ℕ → ℕ) (j : ℕ) : arm f (j+2) = arm f j + f (j+2) := rfl

def paid (L : I → Parent K n) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | j+2 => finrank K (M L (j+2)) - width L j

theorem arm_eq (h : TrueTable w L) (hl : ∀ a i, L a i ≠ 0) (e : ℕ) (he : 2*e ≤ n+2) :
    width L e = arm (fun i => n.choose i ^ 2) e + arm (paid L) e := by
  induction e using Nat.twoStepInduction with
  | zero => simpa [arm_zero,paid] using start_width h 0 (by decide)
  | one => simpa [arm_one,paid] using start_width h 1 (by decide)
  | more j u _ =>
    rw [arm_add,arm_add,paid]
    have hh := (steps h hl j).1 (by omega)
    have ht : finrank K (M L (j+2)) + n.choose (j+2) ^ 2 = width L (j+2) := true_width h _
    have := u (by omega)
    omega

def slack (L : I → Parent K n) (k l : ℕ) :=
  Fintype.card I * n.choose k + n.choose k ^ 2 - (width L k + width L l)

theorem C1 (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ a i, L a i ≠ 0)
    {k l : ℕ} (hk : k+l=n) (ha : 2*k ≤ n+2) (hb : 2*l ≤ n+2) :
    Fintype.card I * n.choose k + n.choose k ^ 2 =
      arm (fun i => n.choose i ^ 2) k + arm (fun i => n.choose i ^ 2) l +
      arm (paid L) k + arm (paid L) l + slack L k l := by
  unfold slack
  have := complementary h hw hk
  have := arm_eq h hl k ha
  have := arm_eq h hl l hb
  omega

end PermAllN.Wave93
