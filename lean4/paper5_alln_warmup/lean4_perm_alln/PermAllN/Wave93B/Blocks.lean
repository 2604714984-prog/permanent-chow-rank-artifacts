module
public import PermAllN.Wave93B.Compress

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def zone (n d : ℕ) : Face n := univ.filter fun i => d ≤ i.val
def blk (n d r : ℕ) := zone n d \ zone n (d+r)
@[simp] theorem zone_mem {i : Fin n} {d} : i ∈ zone n d ↔ d ≤ i.val := by simp [zone]
@[simp] theorem blk_mem {i : Fin n} {d r} :
    i ∈ blk n d r ↔ d ≤ i.val ∧ i.val < d+r := by simp [blk]

theorem zone_card (n d : ℕ) : (zone n d).card = n-d := by
  conv_rhs => rw [← card_range n,← card_range d]
  by_cases hd : d ≤ n
  · rw [← card_sdiff_of_subset (range_mono hd)]
    apply card_bij (fun i _ => i.val)
    · simp
    · intro a _ b _ e; exact Fin.ext e
    · intro i hi; simp at hi; exact ⟨⟨i,hi.1⟩,by simpa using hi.2,rfl⟩
  simp [show zone n d = ∅ by ext; simp; omega,Nat.sub_eq_zero_of_le (by omega : n ≤ d)]

theorem blk_card {d r} (h : d+r ≤ n) : (blk n d r).card = r := by
  unfold blk
  rw [card_sdiff_of_subset (by intro i; simp; omega),zone_card,zone_card]
  omega

noncomputable def patterns : List ℕ → ℕ → List (List ℕ)
  | [], j => [[j]]
  | r :: rs, j => (List.range (min r j + 1)).flatMap fun i =>
      (patterns rs (j-i)).map (List.cons i)

noncomputable def mass (n : ℕ) : ℕ → List ℕ → List ℕ → ℕ
  | d, [], [j] => (n-d).choose j
  | d, r :: rs, i :: is => r.choose i * mass n (d+r) rs is
  | _, _, _ => 0

noncomputable def measureB (f : Face n → ℚ) : ℕ → List ℕ → List ℕ → ℚ
  | d, [], [j] => ∑ S ∈ (zone n d).powersetCard j, f S
  | d, r :: rs, i :: is => ∑ S ∈ (blk n d r).powersetCard i,
      measureB (fun T => f (S ∪ T)) (d+r) rs is
  | _, _, _ => 0

theorem sum_split (f : Face n → ℚ) (d r j : ℕ) (h : d+r ≤ n) :
    ∑ S ∈ (zone n d).powersetCard j, f S =
    ∑ i ∈ Finset.range (min r j+1), ∑ A ∈ (blk n d r).powersetCard i,
      ∑ B ∈ (zone n (d+r)).powersetCard (j-i), f (A ∪ B) := by
  simp_rw [sum_sigma']
  let C := blk n d r
  let D := zone n (d+r)
  have hd : Disjoint C D := disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
  have eq : zone n d = C ∪ D := by ext; simp [C,D]; omega
  symm
  apply sum_bij (fun p _ => p.2.1 ∪ p.2.2)
  · rintro ⟨i,A,B⟩ hp
    simp only [mem_sigma,Finset.mem_range,mem_powersetCard] at hp
    exact mem_powersetCard.mpr ⟨eq.symm ▸ union_subset_union hp.2.1.1 hp.2.2.1,by
      rw [card_union_of_disjoint (hd.mono hp.2.1.1 hp.2.2.1)]; omega⟩
  · rintro ⟨i,A,B⟩ hp ⟨k,U,V⟩ hq e
    simp only [mem_sigma,Finset.mem_range,mem_powersetCard] at hp hq
    change A ∪ B = U ∪ V at e
    have he : A = U := by
      ext x
      have : x ∈ C → x ∉ D := fun h => disjoint_left.mp hd h
      have a : A ⊆ C := hp.2.1.1
      have b : B ⊆ D := hp.2.2.1
      have c : U ⊆ C := hq.2.1.1
      have d : V ⊆ D := hq.2.2.1
      have ze : x ∈ A ∪ B ↔ x ∈ U ∪ V := by rw [e]
      simp only [mem_union] at ze

      grind
    subst U
    have he : B = V := by
      have h₁ := hd.mono hp.2.1.1 hp.2.2.1
      have h₂ := hd.mono hp.2.1.1 hq.2.2.1
      rw [← union_sdiff_cancel_left h₁,e,union_sdiff_cancel_left h₂]
    subst V
    obtain rfl : i = k := by omega
    rfl
  · intro S hs
    obtain ⟨hs,hj⟩ := mem_powersetCard.mp hs
    rw [eq] at hs
    have he : S ∩ C ∪ S ∩ D = S := by rw [← inter_union_distrib_left,inter_eq_left.mpr hs]
    have hm := card_union_of_disjoint (hd.mono (inter_subset_right : S ∩ C ⊆ C) (inter_subset_right : S ∩ D ⊆ D))
    rw [he] at hm
    refine ⟨⟨(S ∩ C).card,S ∩ C,S ∩ D⟩,?_,he⟩
    have hx := card_le_card (inter_subset_right : S ∩ C ⊆ C)
    rw [show C.card = r from blk_card h] at hx
    simp only [mem_sigma,Finset.mem_range,mem_powersetCard]
    exact ⟨by omega,⟨inter_subset_right,trivial⟩,inter_subset_right,by omega⟩
  · intros; rfl


def tot {α : Type} (l : List α) (f : α → ℚ) : ℚ := (l.map f).sum
theorem tot_flat {α β : Type} (l : List α) (g : α → List β) (f : β → ℚ) :
    tot (l.flatMap g) f = tot l (fun i => tot (g i) f) := by
  induction l <;> simp_all [tot]

theorem tot_map {α β : Type} (l : List α) (g : α → β) (f : β → ℚ) :
    tot (l.map g) f = tot l (fun i => f (g i)) := by simp [tot,Function.comp_def]

theorem tot_sum {α β : Type} (l : List α) (s : Finset β) (f : α → β → ℚ) :
    tot l (fun i => ∑ a ∈ s, f i a) = ∑ a ∈ s, tot l (fun i => f i a) := by
  induction l <;> simp_all [tot, sum_add_distrib]

theorem measure_sum (f : Face n → ℚ) (d j : ℕ) (rs : List ℕ) (h : d+rs.sum ≤ n) :
    tot (patterns rs j) (measureB f d rs) = ∑ S ∈ (zone n d).powersetCard j, f S := by
  induction rs generalizing d j f with
  | nil => simp [patterns,tot,measureB]
  | cons r rs ih =>
    rw [List.sum_cons] at h
    rw [sum_split f d r j (by omega),patterns,tot_flat,tot,
      ← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    refine sum_congr rfl fun i hi => ?_
    rw [tot_map]
    simp only [measureB]
    rw [tot_sum]
    exact sum_congr rfl fun _ _ => ih _ _ _ (by omega)

end PermAllN.Wave93B
