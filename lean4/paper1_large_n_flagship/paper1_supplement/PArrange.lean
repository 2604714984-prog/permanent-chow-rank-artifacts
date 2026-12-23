import PGap
import PermExit1P3.Transition

/-! A single order for the scalar rank increments and the high projection. -/
noncomputable section
namespace Paper1.Arrange
open PermExit1P3 PermExit1P3C Finset
open scoped Classical
universe v
variable {ι : Type v} [Fintype ι] {n : ℕ} {r : Reads ι n}
    (o : Split44 r univ) (hn : 3 ≤ n)

def index (o : Split44 r univ) (hn : 3 ≤ n) : IndexOrder ι := by
  obtain ⟨nd,all,_⟩ := o.ordered hn
  have h (i : ι) : o.enum.idxOf i < o.enum.length :=
    List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp (by rw [all]; exact mem_univ i))
  let g (i : ι) : Fin o.enum.length := ⟨_,h i⟩
  have inj : Function.Injective g := Function.LeftInverse.injective
    (g := o.enum.get) (fun i => List.idxOf_get (h i))
  have card : Fintype.card ι = Fintype.card (Fin o.enum.length) := by
    rw [Fintype.card_fin, ← List.toFinset_card_of_nodup nd,all,card_univ]
  exact ⟨_,(Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨inj,card⟩)).symm⟩

theorem position (i j : ι) :
    (index o hn).enum.symm i < (index o hn).enum.symm j ↔
      o.enum.idxOf i < o.enum.idxOf j := by rfl

theorem initial {xs ys : List ι} (eq : o.enum = xs ++ ys) {i j : ι}
    (hi : i ∈ xs) (hj : j ∉ xs) :
    (index o hn).enum.symm i < (index o hn).enum.symm j := by
  rw [position,eq,List.idxOf_append_of_mem hi,List.idxOf_append_of_notMem hj]
  exact (List.idxOf_lt_length_iff.mpr hi).trans_le (Nat.le_add_right ..)

theorem first {xs ys : List ι} (eq : o.enum = xs ++ ys) {i j : ι}
    (hi : i ∈ xs) (hj : j ∈ ys) :
    (index o hn).enum.symm i < (index o hn).enum.symm j := by
  apply initial o hn eq hi
  exact fun h => (List.nodup_append.mp (eq ▸ (o.ordered hn).1)).2.2 j h j hj rfl

theorem before {xs ys : List ι} {i : ι} (eq : o.enum = xs ++ i::ys) :
    (index o hn).beforeEl i = xs.toFinset := by
  have nd : (xs ++ i::ys).Nodup := eq ▸ (o.ordered hn).1
  have hi : i ∉ xs := fun hi =>
    (List.nodup_append.mp nd).2.2 i hi i (List.mem_cons_self ..) rfl
  ext j
  rw [IndexOrder.mem_beforeEl_iff,List.mem_toFinset]
  refine ⟨fun h => ?_,fun hj => initial o hn eq hj hi⟩
  by_contra hj
  rw [position,eq,List.idxOf_append_of_notMem hj,List.idxOf_append_of_notMem hi] at h
  simp at h

def pre (r : Reads ι n) := (r.middle univ).toList ++ (r.whole univ).toList
def post (r : Reads ι n) := (r.small univ).toList ++ (r.tail univ).toList

theorem start (r : Reads ι n) : (pre r).toFinset = r.before univ := by
  simp [pre,Reads.before]

theorem seq : o.enum = (pre r ++ (o.H ++ o.B)) ++ post r := by
  simp only [pre,post,Split44.enum,List.append_assoc]

theorem part (xs : List ι) (i : ι) (ys : List ι) (eq : o.H ++ o.B = xs ++ i::ys) :
    (index o hn).beforeEl i = r.before univ ∪ xs.toFinset := by
  rw [before o hn (xs := pre r ++ xs) (ys := ys ++ post r) (by
    rw [seq,eq]; simp only [List.append_assoc,List.cons_append]), List.toFinset_append,start]

theorem ahead (x : ι) (hx : x ∈ r.before univ) (y : ι) (hy : y ∈ r.hard univ) :
    (index o hn).enum.symm x < (index o hn).enum.symm y := by
  rw [←start,List.mem_toFinset] at hx
  rw [←o.cover,List.mem_toFinset] at hy
  exact first o hn ((seq o).trans (List.append_assoc ..)) hx (List.mem_append_left _ hy)

theorem rest (x : ι) (hx : x ∈ r.before univ ∪ r.hard univ) (y : ι)
    (hy : y ∉ r.before univ ∪ r.hard univ) :
    (index o hn).enum.symm x < (index o hn).enum.symm y := by
  rw [←start,←o.cover,←List.toFinset_append,List.mem_toFinset] at hx hy
  exact initial o hn (seq o) hx hy

theorem high_first (x : ι) (hx : x ∈ o.H.toFinset) (y : ι) (hy : y ∈ o.B.toFinset) :
    (index o hn).enum.symm x < (index o hn).enum.symm y := by
  exact first o hn (xs := pre r ++ o.H) (ys := o.B ++ post r)
    (by rw [seq]; simp only [List.append_assoc])
    (List.mem_append_right _ (List.mem_toFinset.mp hx))
    (List.mem_append_left _ (List.mem_toFinset.mp hy))

end Paper1.Arrange
