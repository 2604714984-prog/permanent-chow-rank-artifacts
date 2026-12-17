module
public import PermAllN.Wave93.Growth
public import Mathlib.Combinatorics.SetFamily.Compression.UV

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

open UV
variable {u v : Fin n} {S T : Face n} {F H O : Finset (Face n)}
abbrev sh (u v : Fin n) (F : Finset (Face n)) := compression {u} {v} F

theorem fixed_mem (h : S ∈ F) (h' : u ∈ S ∨ v ∉ S) : S ∈ sh u v F := by
  apply mem_compression.mpr
  exact .inl ⟨h,by simp [compress,show ¬ (u ∉ S ∧ v ∈ S) by tauto,h]⟩

theorem move_mem (h : S ∈ F) (hu : u ∉ S) (hv : v ∈ S) :
    insert u (S.erase v) ∈ sh u v F := by
  have hne : u ≠ v := fun e => hu (e.symm ▸ hv)
  have he := compress_mem_compression (u := {u}) (v := {v}) h
  rwa [compress_of_disjoint_of_le (by simp [hu]) (by simpa using hv),
    show (S ⊔ {u}) \ {v} = insert u (S.erase v) by ext; simp; grind] at he

theorem sh_cases (h : S ∈ sh u v F) :
    (S ∈ F ∧ (u ∉ S → v ∈ S → insert u (S.erase v) ∈ F)) ∨
    u ∈ S ∧ v ∉ S ∧ insert v (S.erase u) ∈ F := by
  rcases mem_compression.mp h with ⟨ha,hb⟩|⟨ha,B,hb,rfl⟩
  · refine .inl ⟨ha,fun hu hv => ?_⟩
    have hne : u ≠ v := fun e => hu (e.symm ▸ hv)
    rwa [compress_of_disjoint_of_le (by simp [hu]) (by simpa using hv),
      show (S ⊔ {u}) \ {v} = insert u (S.erase v) by ext; simp; grind] at hb
  right
  unfold compress at *
  split_ifs at * with he
  · simp at he
    have hne : u ≠ v := fun e => he.1 (e.symm ▸ he.2)
    refine ⟨by simp [hne],by simp,?_⟩
    rwa [show insert v (((B ⊔ {u}) \ {v}).erase u) = B by ext; simp; grind]
  contradiction

theorem side (hc : Covers F H O) (hs : S ∈ F)
    (hs' : u ∉ S → v ∈ S → insert u (S.erase v) ∈ F)
    (ht : T ∈ H) (ht' : u ∉ T → v ∈ T → insert u (T.erase v) ∈ H)
    (hd : Disjoint S T) : S ∪ T ∈ sh u v O := by
  apply mem_compression.mpr
  refine .inl ⟨hc S hs T ht hd,?_⟩
  unfold compress
  split
  · rename_i he
    simp at he
    rw [disjoint_left] at hd
    rcases he.2 with hv|hv
    · convert hc _ (hs' he.1.1 hv) _ ht (by rw [disjoint_left]; simp; grind) using 1
      ext; simp; grind
    · convert hc _ hs _ (ht' he.1.2 hv) (by rw [disjoint_left]; simp; grind) using 1
      ext; simp; grind
  exact hc S hs T ht hd

theorem moved (hc : Covers F H O) (hu : u ∈ S) (hv : v ∉ S)
    (hs : insert v (S.erase u) ∈ F)
    (ht : T ∈ H) (ht' : u ∉ T → v ∈ T → insert u (T.erase v) ∈ H)
    (hd : Disjoint S T) : S ∪ T ∈ sh u v O := by
  have hne : u ≠ v := by grind
  rw [disjoint_left] at hd
  by_cases hh : v ∈ T
  · apply fixed_mem _ (.inl (mem_union_left _ hu))
    convert hc _ hs _ (ht' (hd hu) hh) (by rw [disjoint_left]; simp; grind) using 1
    ext; simp; grind
  have h := hc _ hs _ ht (by rw [disjoint_left]; simp; grind)
  convert move_mem h (u := u) (v := v) (by simp; grind) (by simp) using 1
  ext; simp; grind

theorem sh_cover (hc : Covers F H O) (u v : Fin n) : Covers (sh u v F) (sh u v H) (sh u v O) := by
  intro S hs T ht hd
  rcases sh_cases hs with ⟨a,b⟩|⟨a,b,c⟩ <;> rcases sh_cases ht with ⟨d,e⟩|⟨d,e,f⟩
  · exact side hc a b d e hd
  · rw [union_comm]
    exact moved (fun T hT S hS h => union_comm S T ▸ hc S hS T hT h.symm) d e f a b hd.symm
  · exact moved hc a b c d e hd
  exact (disjoint_left.mp hd a d).elim

theorem sh_level {j} (h : ∀ S ∈ F, S.card = j) (u v : Fin n) :
    ∀ S ∈ sh u v F, S.card = j := by
  intro S hs
  rcases mem_compression.mp hs with ⟨a,_⟩|⟨_,B,hb,rfl⟩
  · exact h S a
  rw [card_compress (by simp),h B hb]

def score (F : Finset (Face n)) := ∑ S ∈ F, ∑ i ∈ S, i.val

theorem improves (hu : v < u) (h : S ∈ F) (ha : u ∉ S) (hb : v ∈ S)
    (hc : insert u (S.erase v) ∉ F) : score F < score (sh u v F) := by
  let g := compress ({u} : Face n) {v}
  let m := fun T : Face n => ∑ i ∈ T, i.val
  have step (T : Face n) (ht : T ∈ F) (he : g T ∉ F) : m T < m (g T) := by
    unfold g compress at *
    split_ifs at * with e
    · simp at e
      have hne := hu.ne'
      rw [show (T ⊔ {u}) \ {v} = insert u (T.erase v) by ext; simp; grind]
      unfold m
      rw [sum_insert (by simp [e.1]),← add_sum_erase T _ e.2]
      exact Nat.add_lt_add_right hu _
    contradiction
  have hs : g S = insert u (S.erase v) := by
    unfold g
    rw [compress_of_disjoint_of_le (by simp [ha]) (by simpa using hb)]
    have := hu.ne'
    ext; simp; grind
  unfold score sh compression
  rw [sum_union (compress_disjoint ..),filter_image,sum_image compress_injOn,
    ← sum_filter_add_sum_filter_not F (fun T => g T ∈ F) m]
  apply Nat.add_lt_add_left
  apply sum_lt_sum
  · exact fun i hi => (step i (mem_filter.mp hi).1 (mem_filter.mp hi).2).le
  have hm : S ∈ F.filter (fun T => g T ∉ F) := mem_filter.mpr ⟨h,hs.symm ▸ hc⟩
  exact ⟨S,hm,step S h (mem_filter.mp hm).2⟩

def Up (H : Finset (Face n)) :=
  ∀ S ∈ H, ∀ u v, v < u → u ∉ S → v ∈ S → insert u (S.erase v) ∈ H

theorem stabilize {j} (hf : ∀ S ∈ F, S.card = j) (hh : ∀ S ∈ H, S.card = 2)
    (ho : ∀ S ∈ O, S.card = j+2) (hc : Covers F H O) :
    ∃ A B C : Finset (Face n), A.card = F.card ∧ B.card = H.card ∧ C.card = O.card ∧
      (∀ S ∈ A, S.card = j) ∧ (∀ S ∈ B, S.card = 2) ∧ (∀ S ∈ C, S.card = j+2) ∧
      Covers A B C ∧ Up B := by
  classical
  let R := fun A B C : Finset (Face n) => A.card = F.card ∧ B.card = H.card ∧ C.card = O.card ∧
      (∀ S ∈ A, S.card = j) ∧ (∀ S ∈ B, S.card = 2) ∧ (∀ S ∈ C, S.card = j+2) ∧ Covers A B C
  let D := univ.filter fun B => ∃ A C, R A B C
  obtain ⟨B,hB,hmax⟩ := exists_max_image D score
    ⟨H,mem_filter.mpr ⟨mem_univ _,F,O,rfl,rfl,rfl,hf,hh,ho,hc⟩⟩
  obtain ⟨A,C,ha,hb,hc',fa,fb,fc,he⟩ := (mem_filter.mp hB).2
  refine ⟨A,B,C,ha,hb,hc',fa,fb,fc,he,?_⟩
  intro S hs u v hv hu hw
  by_contra hn
  apply (improves hv hs hu hw hn).not_ge
  exact hmax _ (mem_filter.mpr ⟨mem_univ _,sh u v A,sh u v C,
    (card_compression ..).trans ha,(card_compression ..).trans hb,(card_compression ..).trans hc',
    sh_level fa _ _,sh_level fb _ _,sh_level fc _ _,sh_cover he _ _⟩)

end PermAllN.Wave93B

