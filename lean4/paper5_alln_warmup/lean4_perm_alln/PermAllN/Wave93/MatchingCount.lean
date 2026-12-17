module
public import PermAllN.Wave93.Matching

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

def inside (D : Finset (Face n)) (S : Face n) := D.filter (· ⊆ S)

variable {V : Face n} {D H : Finset (Face n)}

theorem incident_sum (h : Matching V H D) {S : Face n} (hs : S ⊆ V) :
    ∑ e ∈ D, (e ∩ S).card = S.card := by
  have he := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := D)
    (fun x e => x ∈ e)
  have hu : ∀ e : Face n, S.filter (· ∈ e) = e ∩ S := by intro e; ext; simp [and_comm]
  unfold bipartiteAbove bipartiteBelow at he
  simp_rw [hu] at he
  rw [← he]
  simpa using sum_congr (s₁ := S) (s₂ := S) rfl (fun x hx => h.2.2 x (hs hx))

theorem matching_card (h : Matching V H D) : D.card * 2 = V.card := by
  rw [← incident_sum h (Subset.refl V)]
  have he : ∑ e ∈ D, (e ∩ V).card = ∑ _ ∈ D, 2 :=
    sum_congr rfl fun e he => by rw [inter_eq_left.mpr (h.2.1 e he).1,(h.2.1 e he).2]
  rw [he,sum_const,smul_eq_mul]

theorem hits_compl (h : Matching V H D) {S : Face n} (hs : S ⊆ V) :
    (inside D S).card + D.card = (inside D (V \ S)).card + S.card := by
  have he (e : Face n) (he : e ∈ D) :
      (if e ⊆ S then 1 else 0) + 1 =
      (if e ⊆ V \ S then 1 else 0) + (e ∩ S).card := by
    have hu := h.2.1 e he
    by_cases ha : e ⊆ S
    · have hb : ¬ e ⊆ V \ S := by
        obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by omega)
        exact fun hn => (mem_sdiff.mp (hn hi)).2 (ha hi)
      simp [ha,hb,hu.2]
    rw [ite_eq_right ha]
    by_cases hb : e ⊆ V \ S
    · have hd : Disjoint e S := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hb hi)).2
      simp [hb,disjoint_iff_inter_eq_empty.mp hd]
    rw [ite_eq_right hb]
    have h₁ : (e ∩ S).card < e.card :=
      card_lt_card ⟨inter_subset_left,fun hn => ha (hn.trans inter_subset_right)⟩
    have h₂ : (e ∩ S).Nonempty := by
      by_contra hh
      exact hb fun x hx => mem_sdiff.mpr ⟨hu.1 hx,fun h => hh ⟨x,mem_inter.mpr ⟨hx,h⟩⟩⟩
    have := card_pos.mpr h₂
    omega
  have := sum_congr rfl he
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,incident_sum h hs] at this
  simpa [inside] using this

theorem hits_add (h : Matching V H D) {S e : Face n} (he : e ∈ D)
    (hd : Disjoint S e) : (inside D (S ∪ e)).card = (inside D S).card + 1 := by
  have hm : e ∉ inside D S := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < e.card by rw [(h.2.1 e he).2]; decide)
    exact fun h => disjoint_left.mp hd ((mem_filter.mp h).2 hi) hi
  suffices ht : inside D (S ∪ e) = insert e (inside D S) by
    rw [ht,card_insert_of_notMem hm]
  ext d
  simp only [inside,mem_filter,mem_insert]
  constructor
  · rintro ⟨hd',hs⟩
    by_cases heq : d = e
    · exact Or.inl heq
    refine Or.inr ⟨hd',fun i hi => (mem_union.mp (hs hi)).resolve_right (fun h₁ => ?_)⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp (h.2.2 i ((h.2.1 e he).1 h₁))
    have hd₁ : d ∈ D.filter (fun m => i ∈ m) := mem_filter.mpr ⟨hd',hi⟩
    have he₁ : e ∈ D.filter (fun m => i ∈ m) := mem_filter.mpr ⟨he,h₁⟩
    rw [ha,mem_singleton] at hd₁ he₁
    exact heq (hd₁.trans he₁.symm)
  rintro (rfl|⟨h₁,h₂⟩)
  · exact ⟨he,subset_union_right⟩
  exact ⟨h₁,h₂.trans subset_union_left⟩

end PermAllN.Wave93
