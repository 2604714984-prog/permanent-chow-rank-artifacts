module
public import PermAllN.Pivots

@[expose] public section
noncomputable section
namespace PermAllN
open PermExit1 Module LinearMap Finset

namespace Six
variable {n : ℕ}
def rows (x : Pair n) := ({x.1.1,x.2.1} : Finset (Fin n))
def cols (x : Pair n) := ({x.1.2,x.2.2} : Finset (Fin n))
def rect (x : Pair n) := rows x ×ˢ cols x

def bad (P : Finset (Cell n)) (x : Pair n) := ascending x ∧ rect x ⊆ P

theorem axes {x : Pair n} (h : ascending x) :
    (rows x).card = 2 ∧ (cols x).card = 2 := by
  unfold ascending at h
  simp [rows,cols,show x.1.1 ≠ x.2.1 by omega,show x.1.2 ≠ x.2.2 by omega]

theorem same {P : Finset (Cell n)} (hp : P.card ≤ 5) {x y : Pair n}
    (hx : bad P x) (hy : bad P y) : rows x = rows y ∧ cols x = cols y := by
  obtain ⟨a,b⟩ := axes hx.1
  obtain ⟨c,d⟩ := axes hy.1
  have hu : (rect x ∪ rect y).card ≤ 5 := (card_le_card (union_subset hx.2 hy.2)).trans hp
  have he := card_union_add_card_inter (rect x) (rect y)
  have hi : rect x ∩ rect y = (rows x ∩ rows y) ×ˢ (cols x ∩ cols y) := by
    ext; simp [rect]; tauto
  rw [hi,rect,rect,card_product,card_product,card_product,a,b,c,d] at he
  have hr := card_le_card (inter_subset_left (s₁ := rows x) (s₂ := rows y))
  have hc := card_le_card (inter_subset_left (s₁ := cols x) (s₂ := cols y))
  have hr2 : (rows x ∩ rows y).card = 2 := by
    have ht := Nat.mul_le_mul_left (rows x ∩ rows y).card (hc.trans b.le)
    unfold rect at hu
    omega
  have hc2 : (cols x ∩ cols y).card = 2 := by
    rw [hr2] at he
    unfold rect at hu
    omega
  exact ⟨(eq_of_subset_of_card_le inter_subset_left (hr2.trans a.symm).ge).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hr2.trans c.symm).ge),
    (eq_of_subset_of_card_le inter_subset_left (hc2.trans b.symm).ge).symm.trans
    (eq_of_subset_of_card_le inter_subset_right (hc2.trans d.symm).ge)⟩

theorem bad_unique {P : Finset (Cell n)} (hp : P.card ≤ 5) {x y : Pair n}
    (hx : x ∈ pairs P P) (hy : y ∈ pairs P P)
    (hx' : bad P x) (hy' : bad P y) : x = y := by
  obtain ⟨r,c⟩ := same hp hx' hy'
  have h1 : x.1.1 ∈ rows y := by rw [← r]; simp [rows]
  have h2 : x.2.1 ∈ rows y := by rw [← r]; simp [rows]
  have h3 : x.1.2 ∈ cols y := by rw [← c]; simp [cols]
  have h4 : x.2.2 ∈ cols y := by rw [← c]; simp [cols]
  simp [rows,cols] at h1 h2 h3 h4
  have u := hx'.1
  have v := hy'.1
  unfold ascending at u v
  apply uniquePair hx hy
  by_cases h : x.1.1 = y.1.1
  · left; constructor <;> apply Prod.ext <;> omega
  · right; constructor <;> apply Prod.ext <;> omega

end Six
end PermAllN
