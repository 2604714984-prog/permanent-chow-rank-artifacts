module

public import PermExit1P2.Column

@[expose] public section
noncomputable section
namespace Perm86.P2
open Real Finset Module Submodule

universe u
variable {K : Type u} [Field K] {n : ℕ} {L : Parent K n}

theorem meanErase (S : Finset (Fin n)) (F : Finset (Fin n) → ℝ)
    (r : ℕ) (hr : r+1 < S.card) :
    ∑ i ∈ S, fixedMean (S.erase i) F (r+1) = S.card * fixedMean S F (r+1) := by
  let p : ℝ := (↑(r+1:ℕ):ℝ)/S.card
  have hp : p < 1 := (div_lt_one (by exact_mod_cast (show 0 < S.card by omega) : (0:ℝ)<S.card)).mpr (by exact_mod_cast hr)
  have e := sum_congr (s₁:=S) rfl (fun i hi => splitUniform S F i hi (r+1) (by omega) hr)
  simp only [mixMean,Nat.add_sub_cancel,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,
    averagePins S F r (by omega)] at e
  apply mul_right_cancel₀ (sub_ne_zero.mpr hp.ne')
  unfold p
  linarith only [e]

theorem fixedUnit (S : Finset (Fin n)) (r : ℕ) (hr : r ≤ S.card) (c : ℝ) :
    fixedMean S (fun _ => c) r = c := by
  have hc : (S.card.choose r:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  rw [fixedMean,sum_const,nsmul_eq_mul,card_powersetCard,mul_div_cancel_left₀ _ hc]

theorem fixedOrder (S : Finset (Fin n)) (r : ℕ) {F G : Finset (Fin n) → ℝ}
    (h : ∀ T ∈ S.powersetCard r, F T ≤ G T) :
    fixedMean S F r ≤ fixedMean S G r :=
  div_le_div_of_nonneg_right (sum_le_sum h) (by positivity)

theorem nullityFree (L : Parent K n) (H : Finset (Fin n)) (i : Fin n)
    (hi : L i ∉ slotSpan L H) : nullity L (insert i H) = nullity L H := by
  have hn : i ∉ H := fun h => hi (subset_span ⟨i,h,rfl⟩)
  have he := finrank_sup_add_finrank_inf_eq (span K {L i}) (slotSpan L H)
  have a : L i ≠ 0 := fun h => hi (h.symm ▸ zero_mem (slotSpan L H))
  have e : span K {L i} ⊓ slotSpan L H = ⊥ := by
    rw [eq_bot_iff]
    rintro v ⟨hv,h⟩
    obtain ⟨c,rfl⟩ := mem_span_singleton.mp hv
    by_cases hc : c = 0
    · simp [hc]
    exact (hi ((slotSpan L H).smul_mem_iff hc |>.mp h)).elim
  rw [e,finrank_bot,add_zero,finrank_span_singleton a] at he
  unfold nullity dim
  rw [spanInsert,he,card_insert_of_notMem hn]
  push_cast
  ring

theorem encounterStep (m k : ℕ) (hk : k+1 < m) {u v w A B : ℝ}
    (hu : u = (m:ℝ)*w) (hv : v = (m:ℝ)*w)
    (h : (k+1:ℝ)/m*(k/(↑(m-1:ℕ):ℝ)*u) +
      (1-(k+1:ℝ)/m)*((k+1:ℝ)/(↑(m-1:ℕ):ℝ)*v) ≤ m*(1-(A+B)/m.choose (k+1))) :
    (↑(k+1:ℕ):ℝ)/m*w ≤ 1-(A+B)/m.choose (k+1) := by
  have hm : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  rw [hu,hv,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one] at h
  have e : (k+1:ℝ)/m*(k/((m:ℝ)-1)*(m*w)) +
      (1-(k+1:ℝ)/m)*((k+1:ℝ)/((m:ℝ)-1)*(m*w)) = m*((↑(k+1:ℕ):ℝ)/m*w) := by
    have a : (0:ℝ) < m := by linarith
    have b : (0:ℝ) < (m:ℝ)-1 := by linarith
    push_cast
    field_simp
    ring
  rw [e] at h
  exact le_of_mul_le_mul_left h (by linarith)

theorem fixedEncounter (m : ℕ) (S H : Finset (Fin n)) (k r : ℕ)
    (hm : S.card=m) (hr : k+r ≤ m) (ind : nullity L H = 0)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (C : ColumnSystem L H S k V) :
    k/(m:ℝ)*fixedMean S (fun T => dependentEvent L (H ∪ T)) r ≤
      1-(finrank K V:ℝ)/m.choose k := by
  induction m using Nat.strong_induction_on generalizing S H k r V with
  | ind m ih =>
    have d : 0 < (m.choose k:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have nn : 0 ≤ 1-(finrank K V:ℝ)/m.choose k :=
      sub_nonneg.mpr ((div_le_one d).mpr (hm ▸ C.cap))
    cases r with
    | zero => rw [fixedMean,powersetCard_zero,sum_singleton,union_empty]
              simpa [dependentEvent,ind] using nn
    | succ r =>
      cases k with
      | zero => simpa using nn
      | succ k =>
        let F := fun T => dependentEvent L (H ∪ T)
        have hk : k+1 < m := by omega
        have hm' : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
        have hp : (↑(k+1:ℕ):ℝ)/m ≤ 1 :=
          (div_le_one hm').mpr (by exact_mod_cast hk.le)
        have g : ∀ i ∈ S, (S.erase i).card = m-1 := fun i hi => by rw [card_erase_of_mem hi,hm]
        by_cases cl : ∃ i ∈ S, L i ∈ slotSpan L H
        · obtain ⟨i,hi,h⟩ := cl
          have a := (C.miss i hi).cap
          rw [g i hi] at a
          have b : (finrank K V:ℝ) ≤ (m-1).choose (k+1) :=
            (C.fullCut i (C.closed i hi h)).symm.le.trans a
          have h₁ : fixedMean S F (r+1) ≤ 1 := by
            apply le_trans _ (fixedUnit S _ (by omega : r+1 ≤ S.card) 1).le
            apply fixedOrder
            intro T _
            unfold F dependentEvent
            split <;> norm_num
          have z := splitWeight m (k+1) (by omega) hk 0 (finrank K V)
          simp only [mixMean,zero_div,mul_zero,zero_add] at z
          have h₂ : (finrank K V:ℝ)/(m-1).choose (k+1) ≤ 1 :=
            (div_le_one (by exact_mod_cast Nat.choose_pos (by omega))).mpr b
          change _ * fixedMean S F _ ≤ _
          linarith only [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hp),
            mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (↑(k+1:ℕ):ℝ)/m),z]
        push Not at cl
        have step : ∀ i ∈ S,
            (k+1:ℝ)/m*(k/(↑(m-1:ℕ):ℝ)*fixedMean (S.erase i) F (r+1)) +
            (1-(k+1:ℝ)/m)*((k+1:ℝ)/(↑(m-1:ℕ):ℝ)*fixedMean (S.erase i)
              (fun T => F (insert i T)) r) ≤ 1-(finrank K V:ℝ)/m.choose (k+1) := by
          intro i hi
          obtain ⟨Y,hY⟩ := (C.cut i).exists_isCompl
          have a := ih (m-1) (by omega) _ _ k (r+1) (g i hi) (by omega) ind (C.hit i hi Y hY)
          have b := ih (m-1) (by omega) _ _ (k+1) r (g i hi) (by omega)
            ((nullityFree L H i (cl i hi)).trans ind) (C.miss i hi)
          have z := splitWeight m (k+1) (by omega) hk (dim Y) (dim (C.cut i))
          rw [← C.dims i Y hY] at z
          simp only [mixMean,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,dim,insert_union] at z a b hp
          unfold F
          simp only [union_insert]
          linarith only [z,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (k+1:ℝ)/m),
            mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hp)]
        have h := sum_le_sum step
        simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,hm] at h
        have u := meanErase S F r (by omega)
        have v := averagePins S F r (by omega)
        rw [hm] at u v
        simpa only [add_zero] using encounterStep m k hk (A:=finrank K V) (B:=0)
          u v (by simpa only [add_zero] using h)
