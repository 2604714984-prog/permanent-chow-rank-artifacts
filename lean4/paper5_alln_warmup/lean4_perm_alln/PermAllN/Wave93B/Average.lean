module
public import PermAllN.Wave93B.Blocks

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def avg {α : Type} (s : Finset α) (f : α → ℚ) := (∑ x ∈ s, f x) / s.card

theorem avg_mono (V : Face n) {a b : ℕ} (ha : a ≤ b) (hb : b ≤ V.card)
    (f g : Face n → ℚ) (h : ∀ A ⊆ V, A.card = a → ∀ B ⊆ V, B.card = b → A ⊆ B → f A ≤ g B) :
    avg (V.powersetCard a) f ≤ avg (V.powersetCard b) g := by
  classical
  let S := V.powersetCard a
  let T := V.powersetCard b
  have row (A : Face n) (hA : A ∈ S) : (T.filter (A ⊆ ·)).card = (V.card-a).choose (b-a) := by
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hA
    rw [← hc,← card_sdiff_of_subset hu,← card_powersetCard]
    apply card_bij' (fun B _ => B \ A) (fun C _ => A ∪ C)
    · intro B hB
      obtain ⟨hm,hs⟩ := mem_filter.mp hB
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff (mem_powersetCard.mp hm).1 le_rfl,
        by rw [card_sdiff_of_subset hs,(mem_powersetCard.mp hm).2]⟩
    · intro C hC
      obtain ⟨hm,hs⟩ := mem_powersetCard.mp hC
      have hd : Disjoint A C := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hm hy)).2 hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset hu (hm.trans sdiff_subset),
        by rw [card_union_of_disjoint hd];omega⟩,subset_union_left⟩
    · exact fun _ h => union_sdiff_of_subset (mem_filter.mp h).2
    · exact fun _ h => union_sdiff_cancel_left (disjoint_left.mpr fun _ hx hy =>
        (mem_sdiff.mp ((mem_powersetCard.mp h).1 hy)).2 hx)
  have col (B : Face n) (hB : B ∈ T) : (S.filter (· ⊆ B)).card = b.choose a := by
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hB
    rw [← hc,← card_powersetCard]
    congr 1
    ext A
    simp only [mem_filter,S,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans hu,h.2⟩,h.1⟩⟩
  let x := (V.card-a).choose (b-a)
  let y := b.choose a
  have he : (∑ A ∈ S, f A) * (x : ℚ) ≤ (∑ B ∈ T, g B) * (y : ℚ) := by
    calc
      _ = ∑ A ∈ S, ∑ B ∈ T, if A ⊆ B then f A else 0 := by
        rw [sum_mul]
        exact sum_congr rfl fun A hA => by rw [← sum_filter,sum_const,row A hA,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ A ∈ S, ∑ B ∈ T, if A ⊆ B then g B else 0 := by
        apply sum_le_sum
        intro A hA
        apply sum_le_sum
        intro B hB
        split
        · exact h _ (mem_powersetCard.mp hA).1 (mem_powersetCard.mp hA).2 _
            (mem_powersetCard.mp hB).1 (mem_powersetCard.mp hB).2 ‹_›
        exact le_rfl
      _ = _ := by
        rw [sum_comm,sum_mul]
        exact sum_congr rfl fun B hB => by rw [← sum_filter,sum_const,col B hB,nsmul_eq_mul,mul_comm]
  have hs : 0 < (S.card : ℚ) := by exact_mod_cast (show 0 < S.card by rw [card_powersetCard];exact Nat.choose_pos (ha.trans hb))
  have ht : 0 < (T.card : ℚ) := by exact_mod_cast (show 0 < T.card by rw [card_powersetCard];exact Nat.choose_pos hb)
  have hx : 0 < (x : ℚ) := by exact_mod_cast Nat.choose_pos (show b-a ≤ V.card-a by omega)
  have hc : (S.card : ℚ) * x = T.card * (y : ℚ) := by
    exact_mod_cast (show S.card * x = T.card * y by rw [card_powersetCard,card_powersetCard];exact (Nat.choose_mul ha).symm)
  apply (div_le_div_iff₀ hs ht).mpr
  apply le_of_mul_le_mul_right _ hx
  change (∑ A ∈ S, f A) * T.card * (x : ℚ) ≤ (∑ B ∈ T, g B) * S.card * (x : ℚ)
  rw [mul_right_comm _ _ (x : ℚ),mul_assoc (∑ B ∈ T, g B),hc,← mul_assoc,mul_right_comm (∑ B ∈ T, g B)]
  exact mul_le_mul_of_nonneg_right he ht.le

noncomputable def density (f : Face n → ℚ) : ℕ → List ℕ → List ℕ → ℚ
  | d, [], [j] => avg ((zone n d).powersetCard j) f
  | d, r :: rs, i :: is => avg ((blk n d r).powersetCard i)
      (fun S => density (fun T => f (S ∪ T)) (d+r) rs is)
  | _, _, _ => 0

theorem density_nn (f : Face n → ℚ) (h : ∀ S, 0 ≤ f S) (d : ℕ) (rs s : List ℕ) :
    0 ≤ density f d rs s := by
  induction rs generalizing f d s with
  | nil =>
    match s with
    | [j] => exact div_nonneg (sum_nonneg fun _ _ => h _) (by positivity)
    | [] | _::_::_ => simp [density]
  | cons r rs ih =>
    cases s
    · simp [density]
    rw [density,avg]
    exact div_nonneg (sum_nonneg fun _ _ => ih _ (fun _ => h _) _ _) (by positivity)

theorem density_mul (f : Face n → ℚ) (d : ℕ) (rs s : List ℕ) (h : d+rs.sum ≤ n) :
    (mass n d rs s : ℚ) * density f d rs s = measureB f d rs s := by
  have aux (t : Finset (Face n)) (g : Face n → ℚ) : (t.card : ℚ) * avg t g = ∑ x ∈ t, g x := by
    by_cases ht : t = ∅
    · simp [ht]
    rw [avg,mul_div_cancel₀ _ (by exact_mod_cast (show t.card ≠ 0 by simpa using ht))]
  induction rs generalizing f d s with
  | nil =>
    match s with
    | [j] =>
      have e := aux ((zone n d).powersetCard j) f
      rwa [card_powersetCard,zone_card] at e
    | [] | _::_::_ => simp [mass,measureB]
  | cons r rs ih =>
    cases s with
    | nil => simp [mass,measureB]
    | cons i is =>
      rw [List.sum_cons] at h
      rw [mass,density,measureB,Nat.cast_mul,mul_comm (r.choose i : ℚ),mul_assoc,
        show (r.choose i : ℚ) = ((blk n d r).powersetCard i).card by rw [card_powersetCard,blk_card (by omega)],
        aux,mul_sum]
      exact sum_congr rfl fun _ _ => ih _ _ _ (by omega)

end PermAllN.Wave93B
