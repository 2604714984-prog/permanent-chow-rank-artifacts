module

public import PermExit1.F3Tree
public import PermExit1.F3Pieces

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Finset MvPolynomial Module LinearMap

variable {K : Type*} [Field K] {n : ℕ} {L : Parent K n} {n2 : 2 ≤ n}

theorem singleWord {j : ℕ} (S : Sub (Fin n) j) :
    embedLayer (Pi.single S (1 : K)) = unit K S.val := by
  funext T
  by_cases h : T.card = j
  · simp [embedLayer_apply,h,Pi.single_apply,unit,Subtype.ext_iff]
  · have ne : T ≠ S.val := by rintro rfl;exact h S.property
    rw [embedLayer_ne _ _ h]
    simp [unit,ne]

theorem expandSlot {hn : 1 ≤ n} (full : width L hn = n) (i : Fin n) :
    ∃ c : Cell n → K, ∑ a, c a • slotMap L (X a) = unit K {i} := by
  have htop : Phi L 1 hn = ⊤ := Submodule.eq_top_of_finrank_eq (by
    unfold width at full
    rw [full]
    simp [Layer,Sub])
  let S : Sub (Fin n) 1 := ⟨{i},card_singleton _⟩
  have hh : Pi.single S (1 : K) ∈ Phi L 1 hn := by rw [htop]; exact Submodule.mem_top
  obtain ⟨v,hv⟩ := hh
  obtain ⟨c,rfl⟩ := (linear K n).surjective v
  refine ⟨c,?_⟩
  have e := embed_phi L 1 hn (firstSymbol c)
  rw [show phi L 1 hn (firstSymbol c) = _ from hv,singleWord] at e
  simpa only [firstSymbol,linear_apply,map_sum,map_smul] using e.symm

def Missing (L : Parent K n) (n2 : 2 ≤ n) (a b : Cell n) : Prop :=
  slotMap L (X a * X b) ∉ graded (J_i L n2)

theorem existsMissing (full : width L (by omega) = n) (proper : J_i L n2 ≠ ⊤) :
    ∃ a b, Missing L n2 a b := by
  by_contra! h
  simp only [Missing,not_not] at h
  have gen (i j : Fin n) (ne : i ≠ j) : unit K {i,j} ∈ graded (J_i L n2) := by
    obtain ⟨c,hc⟩ := expandSlot full i
    obtain ⟨d,hd⟩ := expandSlot full j
    rw [show unit K {i,j} = sqMul (unit K {i}) (unit K {j}) from by
      rw [sqMul_basis];simp [mulBasis,ne],← hc,← hd,map_sum sqMul,LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro a _
    rw [map_smul sqMul,LinearMap.smul_apply,map_sum]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro b _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (by rw [← slotMap_mul];exact h a b)
  apply proper
  refine eq_top_iff.mpr fun u _ ↦ ?_
  rw [show u = ∑ S, u S • Pi.single S (1:K) from by
    funext T; simp [Pi.single_apply]]
  apply Submodule.sum_mem
  intro S _
  apply Submodule.smul_mem
  have he : embedLayer (Pi.single S (1:K)) ∈ graded (J_i L n2) := by
    rw [singleWord]
    obtain ⟨i,j,ij,e⟩ := card_eq_two.mp S.property
    rw [e];exact gen i j ij
  obtain ⟨y,hy,ey⟩ := he
  exact embedLayer_injective ey ▸ hy

theorem Missing.flip {a b : Cell n} (h : Missing L n2 a b) : Missing L n2 b a := by
  unfold Missing
  rw [mul_comm];exact h

theorem supportForm {a : Cell n} {i j : Fin n} (ij : i ≠ j) (s : supportPair L a ⊆ {i,j}) :
    slotMap L (X a) = L i a • unit K {i} + L j a • unit K {j} := by
  funext T
  by_cases h : T.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp h
    rw [slotMap_X]
    by_cases ti : t = i
    · subst t;simp [unit,ij]
    by_cases tj : t = j
    · subst t;simp [unit,ti]
    have z : L t a = 0 := by
      by_contra e
      simpa [ti,tj] using s ((hit L).mpr e)
    simp [unit,ti,tj,z]
  · have ne (t : Fin n) : T ≠ {t} := by rintro rfl;exact h (card_singleton _)
    have z : slotMap L (X a) T = 0 := slotMap_support L (cellOp K a) T h
    simp [z,unit,ne]

theorem supportProduct {a b : Cell n} {i j : Fin n} (ij : i ≠ j)
    (s : supportPair L a ⊆ {i,j}) (t : supportPair L b ⊆ {i,j}) :
    slotMap L (X a * X b) = (L i a * L j b + L j a * L i b) • unit K {i,j} := by
  rw [slotMap_mul,supportForm ij s,supportForm ij t]
  simp [map_add,map_smul,sqMul_basis,mulBasis,ij,ij.symm,smul_smul,add_smul]
  rw [show ({j,i} : Finset (Fin n)) = {i,j} from pair_comm ..,mul_comm (L i b),mul_comm (L j b),add_comm]

variable [CharZero K] {a b : Cell n}

omit [CharZero K] in
theorem physMem (L : Parent K n) (n2 : 2 ≤ n) (q : J_phys K n n2) :
    slotMap L q.val.val ∈ graded (J_i L n2) :=
  ⟨_,⟨q.val,q.property,rfl⟩,embed_phi L 2 n2 q.val⟩

theorem Missing.apart (h : Missing L n2 a b) : ¬sameAxis a b :=
  fun ax ↦ h (physMem L n2 (axisQuad K n2 a b ax))

theorem Missing.swap (h : Missing L n2 a b) : Missing L n2 (a.1,b.2) (b.1,a.2) := by
  intro h'
  have e := physMem L n2 (rectQuad K n2 false a.1 b.1 a.2 b.2)
  change slotMap L (X a * X b - X (a.1,b.2) * X (b.1,a.2)) ∈ _ at e
  rw [map_sub] at e
  exact h (by simpa using Submodule.add_mem _ e h')

theorem Missing.single (h : Missing L n2 a b) (noW1 : noAxisCube L) :
    ∃ i, supportPair L a = {i} := by
  have hne : (supportPair L a).Nonempty := by
    by_contra e
    have z : slotMap L (X a) = 0 := zeroCell (by
      intro i
      by_contra e'
      exact e ⟨i,(hit L).mpr e'⟩)
    apply h
    rw [slotMap_mul,z,map_zero,LinearMap.zero_apply]
    exact Submodule.zero_mem _
  obtain ⟨i,hi⟩ := hne
  refine ⟨i,Subset.antisymm ?_ (singleton_subset_iff.mpr hi)⟩
  intro j hj
  by_contra e
  have ij : i ≠ j := by rintro rfl; exact e (mem_singleton_self _)
  have s := axisBound noW1 (a := a) (b := a) (Or.inl rfl) hi hj ij
  have z := physMem L n2 (axisQuad K n2 a a (Or.inl rfl))
  change slotMap L (X a * X a) ∈ _ at z
  rw [supportProduct ij s s] at z
  have q : L i a * L j a + L j a * L i a ≠ 0 := by
    rw [mul_comm (L j a),← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero ((hit L).mp hi) ((hit L).mp hj))
  have w := (Submodule.smul_mem_iff _ q).mp z
  apply h.swap
  rw [supportProduct ij
    (axisBound noW1 (a := a) (b := (a.1,b.2)) (Or.inl rfl) hi hj ij)
    (axisBound noW1 (a := a) (b := (b.1,a.2)) (Or.inr rfl) hi hj ij)]
  exact Submodule.smul_mem _ _ w

omit [CharZero K] in
theorem singleForm {i : Fin n} (h : supportPair L a = {i}) :
    L i a ≠ 0 ∧ slotMap L (X a) = L i a • unit K {i} := by
  refine ⟨(hit L).mp (by rw [h];simp),?_⟩
  funext T
  by_cases e : T.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp e
    rw [slotMap_X]
    by_cases ti : t = i
    · simp [unit,ti]
    have z : L t a = 0 := by
      by_contra ne
      have := (hit L).mpr ne
      simp [h,ti] at this
    simp [unit,ti,z]
  · have ne : T ≠ {i} := by rintro rfl; exact e (card_singleton _)
    have z : slotMap L (X a) T = 0 := slotMap_support L (cellOp K a) T e
    simp [z,unit,ne]

theorem Missing.other {i j : Fin n} {d : Cell n} (h : Missing L n2 a b)
    (ha : supportPair L a = {i}) (hd : supportPair L d = {j}) (ax : sameAxis d b) :
    i ≠ j := by
  rintro rfl
  obtain ⟨_,ea⟩ := singleForm ha
  obtain ⟨nd,ed⟩ := singleForm hd
  have e := physMem L n2 (axisQuad K n2 d b ax)
  change slotMap L (X d * X b) ∈ _ at e
  rw [slotMap_mul,ed,map_smul sqMul,LinearMap.smul_apply] at e
  apply h
  rw [slotMap_mul,ea,map_smul sqMul,LinearMap.smul_apply]
  exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ nd).mp e)

end PermExit1.F3
