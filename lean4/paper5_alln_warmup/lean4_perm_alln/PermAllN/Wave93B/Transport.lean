module
public import PermAllN.Wave93B.Difference

@[expose] public section
noncomputable section
namespace PermAllN.Wave93B
open PermExit1 Module LinearMap Finset Wave93

variable {n : ℕ}

def indicator (F : Finset (Face n)) (A : Face n) : ℚ := if A ∈ F then 1 else 0

def freq (F : Finset (Face n)) (rs s : List ℕ) :=
  if mass n 0 rs s = 0 then (1 : ℚ) else density (indicator F) 0 rs s

theorem density_le (f : Face n → ℚ) (h : ∀ S, f S ≤ 1) (d) (rs s : List ℕ) :
    density f d rs s ≤ 1 := by
  have av (t : Finset (Face n)) (g : Face n → ℚ) (h : ∀ S, g S ≤ 1) : avg t g ≤ 1 := by
    by_cases he : t = ∅
    · simp [avg,he]
    apply (div_le_iff₀ (show (0 : ℚ) < t.card by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr he))).mpr
    simpa using (sum_le_sum (s := t) (fun i _ => h i))
  induction rs generalizing f d s with
  | nil =>
    match s with
    | [j] => exact av _ _ h
    | [] | _::_::_ => simp [density]
  | cons r rs ih =>
    cases s
    · simp [density]
    rw [density]
    exact av _ _ (fun S => ih _ (fun _ => h _) _ _)

theorem freq_nn (F : Finset (Face n)) (rs s : List ℕ) : 0 ≤ freq F rs s := by
  rw [freq]
  split
  · exact zero_le_one
  exact density_nn _ (fun _ => by simp [indicator];split <;> simp) _ _ _

variable {F H O : Finset (Face n)} {rs : List ℕ} {j : ℕ} {h : Shape}

theorem route_density (hc : Covers F H O) (hh : h.sorted) (hg : GoodShape H h)
    (hr : rs.sum ≤ n) (s t : List ℕ) (he : path h 0 0 rs s t = true ∧ s.sum+2 = t.sum) :
    density (indicator F) 0 rs s ≤ freq O rs t := by
  rw [freq]
  split
  · exact density_le _ (fun _ => by unfold indicator;split <;> simp) _ _ _
  rename_i ht
  apply path_mono hh (by omega) (Nat.pos_of_ne_zero ht) he.1
  intro A _ ha B _ hb hab hfit
  unfold indicator
  by_cases hm : A ∈ F
  · have he' : (B \ A).card = 2 := by rw [card_sdiff_of_subset hab,ha,hb,← he.2];omega
    have hk : B \ A ∈ H := by
      obtain ⟨u,v,hu,hv⟩ := card_eq_two.mp he'
      have e : ∀ i ∈ ({u,v} : Face n), ∀ k ∈ ({u,v} : Face n), i < k → h.cut i.val ≤ k.val :=
        hv ▸ hfit.2
      rw [hv]
      rcases lt_or_gt_of_ne hu with h₁|h₁
      · exact hg u v h₁ (e _ (by simp) _ (by simp) h₁)
      rw [pair_comm]
      exact hg v u h₁ (e _ (by simp) _ (by simp) h₁)
    have he'' := hc A hm _ hk (disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx)
    rw [union_sdiff_of_subset hab] at he''
    simp [hm,he'']
  simp [hm]; split <;> simp

theorem tot_congr {α : Type} (l : List α) (f g : α → ℚ) (h : ∀ a, f a = g a) :
    tot l f = tot l g := by rw [funext h]
theorem tot_mul {α : Type} (l : List α) (c : ℚ) (f : α → ℚ) :
    tot l (fun a => c * f a) = c * tot l f := by induction l <;> simp_all [tot,mul_add]

theorem cash (p : ℕ → ℤ) (hf : ∀ S ∈ F, S.card = j) (hr : rs.sum ≤ n)
    (f : List ℕ → ℚ) (he : ∀ s, 0 < mass n 0 rs s → f s = density (indicator F) 0 rs s) :
    balance f (ledger rs j p 0 n) = p n * (F.card : ℚ) := by
  unfold ledger balance
  rw [tot_map]
  have eq : ∑ S ∈ (zone n 0).powersetCard j, indicator F S = (F.card : ℚ) := by
    unfold indicator
    rw [← sum_filter,show ((zone n 0).powersetCard j).filter (· ∈ F) = F by
      ext S; simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => h.2,fun h => ⟨⟨fun _ _ => zone_mem.mpr (Nat.zero_le _),hf S h⟩,h⟩⟩]
    simp
  rw [← eq,← measure_sum _ _ _ rs (by omega),← tot_mul]
  apply tot_congr
  intro s
  simp only [delta,Int.cast_mul,Int.cast_natCast,mul_assoc]
  rw [← density_mul _ _ _ _ (by omega)]
  by_cases h : mass n 0 rs s = 0
  · simp [h]
  rw [he s (Nat.pos_of_ne_zero h)]

def Pass (h : Shape) (rs : List ℕ) (m j : ℕ) (p q : ℕ → ℤ) (k : ℕ) : Prop :=
  ∃ plan, check h rs (ledger rs j p k m) plan (ledger rs (j+2) q k m) = true

theorem transport {m u v w : ℕ} (hf : ∀ S ∈ F, S.card = j) (ho : ∀ S ∈ O, S.card = j+2)
    (hc : Covers F H O) (hh : h.sorted) (hg : GoodShape H h) (hr : rs.sum ≤ m) (hn : m ≤ n)
    (hpass : ∀ k ≤ 2*j+2, Pass h rs m j (charge u v (j+2)) (charge w 0 j) k) :
    u * n.choose (j+2) * F.card ≤ w * n.choose j * O.card + v * F.card := by
  let f := density (indicator F) 0 rs
  let g := freq O rs
  let p := charge u v (j+2)
  let q := charge w 0 j
  have run (x : ℕ) (hx : m ≤ x) (k : ℕ) (hk : k ≤ 2*j+2+1) :
      balance f (ledger rs j p k x) ≤ balance g (ledger rs (j+2) q k x) := by
    induction x, hx using Nat.le_induction generalizing k with
    | base =>
      by_cases ht : k ≤ 2*j+2
      · obtain ⟨plan,hp⟩ := hpass k ht
        exact check_sound (fun s => density_nn _ (fun _ => by unfold indicator;split <;> simp) _ _ _)
          (freq_nn O rs) (route_density hc hh hg (by omega)) hp
      rw [show k=2*j+2+1 by omega,ledger_end hr _ (by omega) f _ le_rfl,
        ledger_end hr _ (by omega) g _ le_rfl]
    | succ x hx ih =>
      by_cases ht : k ≤ 2*j+2
      · rw [ledger_step,ledger_step]
        exact add_le_add (ih k hk) (ih _ (by omega))
      rw [show k=2*j+2+1 by omega,ledger_end hr _ (by omega) f _ (by omega),
        ledger_end hr _ (by omega) g _ (by omega)]
  have e := run n hn 0 (Nat.zero_le _)
  rw [cash p hf (hr.trans hn) f (fun _ _ => rfl),cash q ho (hr.trans hn) g
    (fun _ h => ite_eq_right h.ne')] at e
  unfold p q charge at e
  push_cast at e
  rw [sub_zero,sub_mul] at e
  exact_mod_cast sub_le_iff_le_add.mp e

end PermAllN.Wave93B

