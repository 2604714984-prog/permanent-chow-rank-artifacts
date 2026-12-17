module
public import PermAllN.Wave93.Boundary

@[expose] public section
noncomputable section
namespace PermAllN.Wave93
open PermExit1 Module LinearMap Finset

variable {K I : Type*} [Field K] {n : ℕ}

variable {F H O : Finset (Face n)} {j : ℕ}

def missed (F O : Finset (Face n)) (j : ℕ) :=
  (levels n (j+2) \ O).filter (fun V => 0 < (inside F V).card)

theorem missed_facts {V} (hv : V ∈ missed F O j) :
    V.card = j+2 ∧ V ∉ O ∧ ∃ S ∈ F, S ⊆ V := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hv
  obtain ⟨S,hs⟩ := card_pos.mp h₂
  obtain ⟨h₃,h₄⟩ := mem_sdiff.mp h₁
  exact ⟨(mem_powersetCard.mp h₃).2,h₄,S,mem_filter.mp hs⟩

theorem gap_pair (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O)
    {V S} (hv : V ∈ missed F O j) (hs : S ∈ F) (hsv : S ⊆ V) :
    V \ S ∈ levels n 2 \ H := by
  have h := missed_facts hv
  refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,fun he => h.2.1 ?_⟩
  · rw [card_sdiff_of_subset hsv,h.1,hf S hs]; omega
  · simpa only [union_sdiff_of_subset hsv] using hc S hs _ he disjoint_sdiff_self_right

def swaps (H : Finset (Face n)) (W : Face n) :=
  (W ×ˢ holes H).image (fun p => insert p.2 (W.erase p.1))

theorem swap_back (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O)
    {V U : Face n} (hv : V ∈ missed F O j) (hu : U ⊆ V) (he : U.card = j+1)
    (hm : Mixed F j U) {x} (hx : x ∉ V) : V ∈ swaps H (insert x U) := by
  obtain ⟨S,hS,hs,_⟩ := hm
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (V \ U).card = 1 by
    rw [card_sdiff_of_subset hu,he,(missed_facts hv).1]; omega)
  have h₁ : z ∈ V \ U := by simp [hz]
  have h₂ : z ∈ holes H := mem_biUnion.mpr ⟨V \ S,gap_pair hf hc hv hS (hs.trans hu),
    mem_sdiff.mpr ⟨(mem_sdiff.mp h₁).1,fun h => (mem_sdiff.mp h₁).2 (hs h)⟩⟩
  refine mem_image.mpr ⟨(x,z),mem_product.mpr ⟨mem_insert_self ..,h₂⟩,?_⟩
  have hx' : x ∉ U := fun he => hx (hu he)
  change insert z ((insert x U).erase x) = V
  rw [erase_insert hx',← singleton_union,← hz,union_comm,union_sdiff_of_subset hu]

theorem many_switches (hn : 1024 ≤ n) (hj : j ≤ 3)
    (hb : (holes H).card ≤ 16) (hf : ∀ S ∈ F, S.card = j) (hc : Covers F H O)
    {V : Face n} (hv : V.card ≤ j+2) (hm : Mixed F j V)
    (R : Finset (Face n)) (hr : ∀ W ∈ mixedSet F O j, V ∈ missed F O j → V ∈ swaps H W → W ∈ R)
    (ha : V ∈ missed F O j ∨ mixedSet F O j ⊆ R) : 1000 ≤ R.card := by
  obtain ⟨U,hu,he,hmu,hex⟩ := extend_seam hf hc hm
  have hl : 1000 ≤ (V ∪ holes H)ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_union_le V (holes H)
    omega
  apply hl.trans
  apply card_le_card_of_injOn (fun x => insert x U)
  · intro x hx
    rcases ha with ha|ha
    · exact hr _ (hex x hx) ha (swap_back hf hc ha hu he hmu
        (fun he => mem_compl.mp hx (mem_union_left _ he)))
    exact ha (hex x hx)
  intro x hx y _ e
  change insert x U = insert y U at e
  have hx' : x ∈ insert y U := by rw [← e]; simp
  exact (mem_insert.mp hx').resolve_right (fun h => mem_compl.mp hx (mem_union_left _ (hu h)))

theorem mixed_bound (hn : 1024 ≤ n) (hj : j ≤ 3)
    (hb : (holes H).card ≤ 16) (hf : ∀ S ∈ F, S.card = j) (ho : ∀ Z ∈ O, Z.card = j+2)
    (hc : Covers F H O) :
    (mixedSet F (missed F O j) j).card * 1000 ≤ (mixedSet F O j).card * ((j+2)*16) := by
  classical
  apply card_mul_le_card_mul (fun V W => V ∈ swaps H W)
  · intro V hv
    obtain ⟨hv,hm⟩ := mixed_iff.mp hv
    exact many_switches hn hj hb hf hc (missed_facts hv).1.le hm _
      (fun _ hw _ e => mem_filter.mpr ⟨hw,e⟩) (.inl hv)
  · intro W hw
    apply (card_le_card (show _ ⊆ swaps H W from fun _ he => (mem_filter.mp he).2)).trans
    apply card_image_le.trans
    rw [card_product,ho W (mixed_iff.mp hw).1]
    exact Nat.mul_le_mul_left _ hb

end PermAllN.Wave93
