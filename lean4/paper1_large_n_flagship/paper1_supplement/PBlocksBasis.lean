import PermExit1.F4Edge
import PermExit1.F3Shadow

/-! Transfer of blocks. The basis is an arbitrary inclusion-maximal direct
family of polar spaces. The ambient operator space may have a common kernel. -/
noncomputable section
namespace Paper1.Blocks
open PermExit1 PermExit1.F4_0 Module LinearMap Finset
open scoped Classical

set_option maxHeartbeats 1600000
universe u v
variable {K : Type u} [Field K] {ι : Type v} {n j : ℕ}
variable (L : ι → Parent K n) (B : Finset ι) (hj : j ≤ n)

abbrev Polar (i : ι) := range (polarMap (term (L i)) j hj)
abbrev Tuple := ∀ b : B, Qi (L b) j hj

def joint : Op K n j →ₗ[K] Tuple L B hj :=
  LinearMap.pi fun b : B => read (L b) j hj

def Direct := iSupIndep (fun b : B => Polar L hj b)

structure MaximalBlocks (E : Finset ι) : Prop where
  sub : B ⊆ E
  direct : Direct L B hj
  maximal : ∀ C, B ⊆ C → C ⊆ E → Direct L C hj → C ⊆ B

theorem exists_maximal (E : Finset ι) : ∃ A, MaximalBlocks L A hj E := by
  let F := E.powerset.filter fun A => Direct L A hj
  have h₀ : Direct L ∅ hj := by
    apply iSupIndep_def.mpr
    intro b
    exact False.elim (notMem_empty _ b.property)
  obtain ⟨A,hA,hm⟩ := exists_max_image F Finset.card ⟨∅, by simp [F,h₀]⟩
  obtain ⟨hs,hd⟩ := mem_filter.mp hA
  exact ⟨A,mem_powerset.mp hs,hd,fun C hC hs' hd' =>
    (eq_of_subset_of_card_le hC (hm C (mem_filter.mpr ⟨mem_powerset.mpr hs',hd'⟩))).ge⟩

variable [CharZero K]

theorem zeros (q : Op K n j) :
    q ∈ IF L B j hj ↔ ∀ i ∈ B, read (L i) j hj q = 0 := by
  simp only [IF,Submodule.mem_iInf,← read_ker,mem_ker]

theorem joint_ker : ker (joint L B hj) = IF L B j hj := by
  ext q
  rw [zeros,mem_ker]
  change (fun b : B => read (L b) j hj q) = (fun _ => 0) ↔ _
  exact ⟨fun h i hi => congrFun h ⟨i,hi⟩, fun h => funext fun b => h b b.property⟩

theorem polar_disjoint (C : Finset ι) :
    Disjoint (Z L B j hj) (Z L C j hj) ↔ IF L B j hj ⊔ IF L C j hj = ⊤ := by
  have e := (polarPair K n j).injective
  rw [disjoint_iff,← (Submodule.map_injective_of_injective e).eq_iff,
    Submodule.map_inf _ e,Submodule.map_bot,Z,Z,
    (polarIdentification L B j hj).1,(polarIdentification L C j hj).1,
    ← Submodule.dualAnnihilator_sup_eq,← Submodule.dualAnnihilator_top,
    Subspace.dualAnnihilator_inj]

theorem isolate_iff (i : ι) :
    Disjoint (Polar L hj i) (Z L B j hj) ↔
      ∀ x : Qi (L i) j hj, ∃ q ∈ IF L B j hj, read (L i) j hj q = x := by
  have hz : Z L {i} j hj = Polar L hj i := by simp [Z,Polar]
  have ha : IF L {i} j hj = Ann (term (L i)) j hj := by simp [IF]
  rw [← hz,polar_disjoint,ha,← read_ker]
  constructor
  · intro h x
    obtain ⟨q,rfl⟩ := read_surj (L i) j hj x
    obtain ⟨u,hu,v,hv,hq⟩ := Submodule.mem_sup.mp
      (show q ∈ ker (read (L i) j hj) ⊔ IF L B j hj by rw [h]; trivial)
    exact ⟨v,hv,by rw [← hq,map_add,mem_ker.mp hu,zero_add]⟩
  · intro h
    apply top_unique
    intro q _
    obtain ⟨v,hv,he⟩ := h (read (L i) j hj q)
    exact Submodule.mem_sup.mpr ⟨q-v,mem_ker.mpr (by rw [map_sub,he,sub_self]),
      v,hv,sub_add_cancel _ _⟩

omit [CharZero K] in
theorem rest_eq (b : B) :
    (⨆ i : B, ⨆ _ : i ≠ b, Polar L hj i) = Z L (others B b) j hj := by
  apply le_antisymm
  · refine iSup₂_le fun i ne => le_iSup₂_of_le i.val ?_ le_rfl
    exact mem_erase.mpr ⟨fun e => ne (Subtype.ext e),i.property⟩
  · refine iSup₂_le fun i hi => ?_
    obtain ⟨ne,hb⟩ := mem_erase.mp hi
    exact le_iSup₂_of_le (⟨i,hb⟩ : B) (fun e => ne (congrArg Subtype.val e)) le_rfl

theorem direct_iff : Direct L B hj ↔ Function.Surjective (joint L B hj) := by
  unfold Direct
  rw [iSupIndep_def]
  simp_rw [rest_eq, isolate_iff]
  constructor
  · intro h x
    choose q hq e using fun b : B => h b (x b)
    refine ⟨∑ b, q b,funext fun i => ?_⟩
    change read (L i) j hj (∑ b, q b) = x i
    rw [map_sum,sum_eq_single i]
    · exact e i
    · intro b _ ne
      exact (zeros _ _ _ _).mp (hq b) i.val
        (mem_erase.mpr ⟨fun h' => ne (Subtype.ext h'.symm),i.property⟩)
    · simp
  · intro h b y
    obtain ⟨q,e⟩ := h (Pi.single b y)
    change (fun i : B => read (L i) j hj q) = Pi.single b y at e
    refine ⟨q,(zeros _ _ _ _).mpr ?_,(congrFun e b).trans (Pi.single_eq_same _ _)⟩
    intro i hi
    obtain ⟨ne,hb⟩ := mem_erase.mp hi
    exact (congrFun e ⟨i,hb⟩).trans (Pi.single_eq_of_ne
      (show (⟨i,hb⟩ : B) ≠ b from fun h' => ne (congrArg Subtype.val h')) _)

end Paper1.Blocks
