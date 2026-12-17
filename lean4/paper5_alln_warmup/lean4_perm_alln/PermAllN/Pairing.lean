module
public import PermAllN.Values

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
open MvPolynomial

variable {K I : Type*} [Field K] [Fintype I]

def pairing (w : I → K) :
    Ambient K I 6 2 →ₗ[K] Dual K (Ambient K I 6 4) :=
  LinearMap.mk₂ K (fun x y => ∑ i, w i * PermExit1.top (by decide : 2 ≤ 6) (x i) (y i))
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_left_comm])
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum,mul_left_comm])

theorem pairing_inj (w : I → K) (hw : ∀ a, w a ≠ 0) : Function.Injective (pairing w) := by
  classical
  rw [← ker_eq_bot,ker_eq_bot']
  intro x hx
  funext i
  apply pair_detect (k := 4) (by decide)
  intro y
  have he := LinearMap.congr_fun hx (Pi.single i y)
  change ∑ a, w a * PermExit1.top (by decide : 2 ≤ 6) (x a) ((Pi.single i y : Ambient K I 6 4) a) = 0 at he
  rw [Fintype.sum_eq_single i,Pi.single_eq_same,top_eq_mul] at he
  · exact (mul_eq_zero.mp he).resolve_left (hw i)
  · intro j h
    simp [Pi.single_eq_of_ne h]

abbrev J (K : Type*) [Field K] := ker (Board.polar K 6 2)
abbrev extra (L : I → Parent K 6) := (joint L 2).domRestrict (J K)
abbrev delta (L : I → Parent K 6) := finrank K (LinearMap.range (extra L))

theorem zero_pair {w : I → K} {L : I → Parent K 6} (h : TrueTable w L)
    (D : J K) (E : Op K 6 4) : pairing w (extra L D) (joint L 4 E) = 0 := by
  have hz : act D.val.val (target K 6).val = 0 := D.property
  have he : constantCoeff (act (E.val * D.val.val) (target K 6).val) = 0 := by
    rw [act_mul,hz,map_zero,map_zero]
  rw [mul_comm, ← show PermExit1.eval w L = target K 6 from h] at he
  simp only [PermExit1.eval,Submodule.coe_sum,Submodule.coe_smul_of_tower,map_sum,map_smul,
    constantCoeff_smul,smul_eq_mul] at he
  change ∑ i, w i * PermExit1.top (by decide : 2 ≤ 6) (joint L 2 D.val i) (joint L 4 E i) = 0
  simp only [top_eq_mul, embed_joint, ← slotMap_mul]
  exact he

variable [CharZero K] {w : I → K} {L : I → Parent K 6}

theorem complementary (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) :
    width L 2 + width L 4 ≤ 15 * Fintype.card I + 225 := by
  let U := LinearMap.range (extra L)
  let V := LinearMap.range (joint L 4)
  have hi : U.map (pairing w) ≤ V.dualAnnihilator := by
    rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
    apply (V.mem_dualAnnihilator _).mpr
    rintro _ ⟨E,rfl⟩
    exact zero_pair h D E
  have hh := Submodule.finrank_mono hi
  have hin : Function.Injective ((pairing w).domRestrict U) :=
    (pairing_inj w hw).comp Subtype.val_injective
  rw [← range_domRestrict, finrank_range_of_inj hin] at hh
  have he := Subspace.finrank_add_finrank_dualAnnihilator_eq V
  rw [ambient_dim, show Nat.choose 6 4 = 15 by decide] at he
  have hw2 : finrank K U + 225 = width L 2 := true_width h 2
  change finrank K V + _ = _ at he
  change width L 2 + finrank K V ≤ _
  omega

theorem delta_le (h : TrueTable w L) (hw : ∀ i, w i ≠ 0) (hl : ∀ a i, L a i ≠ 0)
    (hm : Fintype.card I ≤ 31) : delta L ≤ 7 := by
  have h1 := complementary h hw
  have h2 : width L 2 + 225 ≤ width L 4 := (steps h hl 2).1 (by decide)
  have h3 : delta L + 225 = width L 2 := true_width h 2
  omega

end Six
end PermAllN
