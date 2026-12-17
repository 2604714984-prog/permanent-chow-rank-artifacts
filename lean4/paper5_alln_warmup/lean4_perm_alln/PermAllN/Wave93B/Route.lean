module
public import PermAllN.Wave93B.Average

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

structure Shape where
  a : ℕ
  b : ℕ
  c : ℕ

def Shape.cut (h : Shape) (d : ℕ) := if d=0 then h.a else if d=1 then h.b else if d=2 then h.c else 0

def GoodShape (H : Finset (Face n)) (h : Shape) :=
  ∀ u v : Fin n, u < v → h.cut u.val ≤ v.val → {u,v} ∈ H

def Shape.sorted (h : Shape) := h.c ≤ h.b ∧ h.b ≤ h.a

theorem cut_anti {h : Shape} (he : h.sorted) {d e} (hde : d ≤ e) : h.cut e ≤ h.cut d := by
  unfold Shape.sorted at he
  unfold Shape.cut
  split_ifs <;> omega

def edgeTest (h : Shape) (d low i j : ℕ) : Bool :=
  decide (i ≤ j) && (decide (i=j) || (decide (low ≤ d) && (decide (j ≤ i+1) || decide (h.cut d ≤ d))))

def nextLow (h : Shape) (d low i j : ℕ) := if i=j then low else h.cut d

noncomputable def path (h : Shape) : ℕ → ℕ → List ℕ → List ℕ → List ℕ → Bool
  | d, low, [], [i], [j] => edgeTest h d low i j
  | d, low, r::rs, i::s, j::t => edgeTest h d low i j &&
      path h (d+r) (nextLow h d low i j) rs s t
  | _, _, _, _, _ => false

def Fits (h : Shape) (lo : ℕ) (S : Face n) :=
  (∀ u ∈ S, lo ≤ u.val) ∧ ∀ u ∈ S, ∀ v ∈ S, u < v → h.cut u.val ≤ v.val

theorem pack {h : Shape} (hh : h.sorted) {d lo i j : ℕ} (he : edgeTest h d lo i j)
    {A B R : Face n} (ha : A ⊆ B) (hi : A.card = i) (hj : B.card = j)
    (hd : ∀ u ∈ B, d ≤ u.val)
    (hr : Fits h (nextLow h d lo i j) R) (hs : ∀ u ∈ B, ∀ v ∈ R, u < v) :
    Fits h lo ((B \ A) ∪ R) := by
  by_cases eq : i=j
  · have e : A = B := eq_of_subset_of_card_le ha (by omega)
    simpa [nextLow,eq,e] using hr
  simp [edgeTest,eq] at he
  simp [nextLow,eq] at hr
  have small {u v} (hu : u ∈ B \ A) (hv : v ∈ B \ A) (hlt : u < v) : h.cut u.val ≤ v.val := by
    have h₁ := cut_anti hh (hd _ (mem_sdiff.mp hu).1)
    have h₂ := hd _ (mem_sdiff.mp hv).1
    have h₃ := one_lt_card.mpr ⟨u,hu,v,hv,hlt.ne⟩
    rw [card_sdiff_of_subset ha] at h₃
    omega
  constructor
  · intro u hu
    rcases mem_union.mp hu with hu|hu
    · exact he.2.1.trans (hd _ (mem_sdiff.mp hu).1)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < B.card by omega)
    exact he.2.1.trans ((hd x hx).trans (hs x hx u hu).le)
  intro u hu v hv e
  rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
  · exact small hu hv e
  · exact (cut_anti hh (hd _ (mem_sdiff.mp hu).1)).trans (hr.1 _ hv)
  · exact (e.asymm (hs _ (mem_sdiff.mp hv).1 _ hu)).elim
  exact hr.2 u hu v hv e

theorem path_mono {h : Shape} (hh : h.sorted) {d lo : ℕ} {rs s t : List ℕ}
    (hsize : d+rs.sum ≤ n) (ht : 0 < mass n d rs t) (he : path h d lo rs s t)
    (f g : Face n → ℚ)
    (hm : ∀ A ⊆ zone n d, A.card = s.sum → ∀ B ⊆ zone n d, B.card = t.sum →
      A ⊆ B → Fits h lo (B \ A) → f A ≤ g B) :
    density f d rs s ≤ density g d rs t := by
  induction rs generalizing d lo s t f g with
  | nil =>
    match s,t with
    | [i],[j] =>
      rw [path] at he
      rw [mass] at ht
      have hi := he
      simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq] at hi
      apply avg_mono _ hi.1 (by rw [zone_card]; exact le_of_not_gt fun hlt => ht.ne' (Nat.choose_eq_zero_of_lt hlt))
      intro A ha hc B hb hc' hu
      apply hm A ha (by simpa using hc) B hb (by simpa using hc') hu
      simpa using pack hh he hu hc hc' (fun _ hx => zone_mem.mp (hb hx))
        (R := ∅) (by simp [Fits]) (by simp)
    | [],_ | _::_::_,_ | [_],[] | [_],_::_::_ => simp [path] at he
  | cons r rs ih =>
    cases s with
    | nil => simp [path] at he
    | cons i s =>
      cases t with
      | nil => simp [path] at he
      | cons j t =>
        simp only [path,Bool.and_eq_true] at he
        rw [mass] at ht
        have h₁ := Nat.pos_of_ne_zero (left_ne_zero_of_mul ht.ne')
        have h₂ := Nat.pos_of_ne_zero (right_ne_zero_of_mul ht.ne')
        rw [List.sum_cons] at hsize
        have hi := he.1
        simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq] at hi
        rw [density,density]
        apply avg_mono _ hi.1 (by rw [blk_card (by omega)]; exact le_of_not_gt fun hlt => h₁.ne' (Nat.choose_eq_zero_of_lt hlt))
        intro A ha hc B hb hc' hu
        apply ih (by omega) h₂ he.2
        intro C hC hcc D hD hdd hcd hfit
        have hd : Disjoint B D := disjoint_left.mpr fun _ hx hy =>
          (mem_sdiff.mp (hb hx)).2 (hD hy)
        apply hm (A ∪ C) (union_subset (ha.trans sdiff_subset)
          (fun _ hx => zone_mem.mpr (le_trans (Nat.le_add_right ..) (zone_mem.mp (hC hx)))))
          (by rw [card_union_of_disjoint (hd.mono hu hcd),hc,hcc,List.sum_cons])
          (B ∪ D) (union_subset (hb.trans sdiff_subset)
          (fun _ hx => zone_mem.mpr (le_trans (Nat.le_add_right ..) (zone_mem.mp (hD hx)))))
          (by rw [card_union_of_disjoint hd,hc',hdd,List.sum_cons]) (union_subset_union hu hcd)
        rw [show (B ∪ D) \ (A ∪ C) = (B \ A) ∪ (D \ C) by
          rw [disjoint_left] at hd; ext; simp; grind]
        apply pack hh he.1 hu hc hc' (fun _ hx => (blk_mem.mp (hb hx)).1) hfit
        exact fun _ hx _ hy => Nat.lt_of_lt_of_le (blk_mem.mp (hb hx)).2
          (zone_mem.mp (hD (mem_sdiff.mp hy).1))

end PermAllN.Wave93B
