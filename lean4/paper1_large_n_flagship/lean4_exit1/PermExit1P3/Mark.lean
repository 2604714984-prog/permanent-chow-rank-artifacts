module

public import PermExit1P3.Roots

@[expose] public section
noncomputable section
namespace PermExit1P3

open Finset

theorem coordinateLoss {D C v b k : ℝ} (hd : 100 ≤ D) (b0 : 0 ≤ b) (bc : b ≤ C)
    (hv : v ≤ C) (h : k ≤ C-b) (split : D*k ≤ D*C-C ∨ 100*v ≤ 99*C) :
    C-b ≤ D*(C-b-k + min b (C-b) + (C-v)) := by
  have h1 : 1 ≤ D := by linarith
  have h0 : 0 ≤ D := by linarith
  have h2 := mul_nonneg h0 (sub_nonneg.mpr hv)
  have h3 := mul_nonneg h0 (sub_nonneg.mpr h)
  rcases le_total b (C-b) with hb|hb
  · rw [min_eq_left hb]
    rcases split with h4|h4
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hv)]
  · rw [min_eq_right hb]
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr bc)]

variable {n p l : ℕ} {ι : Type*}

structure HighElimination (S : Finset ι) (n p : ℕ) (R Rdag theta psi : ℝ) where
  v : ι → ℝ
  b : ι → ℝ
  kept : ι → ℝ
  cap : ∀ i ∈ S, 0 ≤ b i ∧ b i ≤ v i ∧ v i ≤ n.choose p
  overlap : ∀ i ∈ S, kept i ≤ (n.choose p:ℝ)-b i
  witness : ∀ i ∈ S, let D := 100*(n:ℝ)^5
    D * kept i ≤ D * n.choose p - n.choose p ∨ 100*v i ≤ 99*(n.choose p:ℝ)
  rankStep : R-Rdag ≤ ∑ i ∈ S, kept i
  increments : (∑ i ∈ S, (v i - b i)) ≤ R
  high : (∑ i ∈ S, ((n.choose p:ℝ) - v i)) ≤ theta
  distance : (∑ i ∈ S, min (b i) ((n.choose p:ℝ)-b i)) ≤ psi

theorem eliminateHigh {S : Finset ι} {R Rdag theta psi : ℝ}
    (a : HighElimination S n p R Rdag theta psi) (hn : 1 ≤ n) :
    R ≤ 100*(n:ℝ)^5*(Rdag+2*theta+psi) := by
  let D := 100*(n:ℝ)^5
  let C := (n.choose p:ℝ)
  have hd : 100 ≤ D := by
    have h := one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast hn) (n:=5)
    unfold D; linarith
  have hd' : 0 ≤ D := by linarith
  have h := sum_le_sum (s:=S) (fun i hi => coordinateLoss hd (a.cap i hi).1
    ((a.cap i hi).2.1.trans (a.cap i hi).2.2)
    (a.cap i hi).2.2 (a.overlap i hi) (a.witness i hi))
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_sub_distrib (g := a.kept)] at h
  have hs : (∑ i ∈ S, (C-a.b i)) ≤ R+theta := by
    have t : ∑ i ∈ S, (C-a.b i) =
        (∑ i ∈ S, (a.v i-a.b i)) + ∑ i ∈ S, (C-a.v i) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun _ _ => by ring)
    rw [t]
    exact add_le_add a.increments a.high
  change R ≤ D*_
  have hh : (∑ i ∈ S, (C-a.v i)) ≤ theta := a.high
  have hp : (∑ i ∈ S, min (a.b i) (C-a.b i)) ≤ psi := a.distance
  have k : 0 ≤ theta := le_trans (sum_nonneg (fun i hi => sub_nonneg.mpr (a.cap i hi).2.2)) hh
  have ht := mul_le_mul_of_nonneg_left hh hd'
  have hp' := mul_le_mul_of_nonneg_left hp hd'
  have hr := mul_le_mul_of_nonneg_left a.rankStep hd'
  have hm := mul_le_mul_of_nonneg_left hs (show 0 ≤ D-1 by linarith)
  unfold C at *
  linarith

theorem markGap {S : Finset ι} (s : BoardScale n p l)
    {R Rdag theta psi low q J err A Rafter : ℝ}
    (a : HighElimination S n p R Rdag theta psi)
    (ht : 0 ≤ theta) (hp : 0 ≤ psi) (hl : 0 ≤ low) (hq : 0 ≤ q)
    (hJ : 0 ≤ J) (cap : J ≤ (n:ℝ)^4) (he : 0 ≤ err)
    (error : err ≤ J*theta+low+q)
    (board : Rdag ≤ (9:ℝ)^(Nat.sqrt n+1) * ((Nat.sqrt n+1:ℕ):ℝ)^2 * J * (n:ℝ)^2 * err)
    (joint : Rafter ≤ J*q)
    (bind : A = (theta+psi)/n.choose p + low/n.choose l) :
    R/(n.choose l:ℝ) ≤ L_n_cost n * (A+q/n.choose l) ∧ Rafter ≤ J*q := by
  refine ⟨?_,joint⟩
  obtain ⟨hpl,hp5,hpn⟩ := s.degrees
  have hcp : 0 < n.choose p := Nat.choose_pos (by omega)
  have hcl : 0 < n.choose l := Nat.choose_pos (by omega)
  let d := (n.choose l:ℝ)
  let W := (9:ℝ)^(Nat.sqrt n+1)
  let x := theta+psi+low+q
  have hx : 0 ≤ x := by unfold x; positivity
  have hw : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hc : (n.choose p:ℝ) ≤ d := by unfold d; exact_mod_cast s.mass.2
  have hx' : x ≤ (A+q/d)*d := by
    rw [bind]
    have hd : 0 < d := by unfold d; positivity
    have le := div_le_div_of_nonneg_left (show 0 ≤ theta+psi by positivity)
      (by positivity : 0 < (n.choose p:ℝ)) hc
    unfold x
    rw [← div_le_iff₀ hd, add_div,add_div]
    exact add_le_add (add_le_add le le_rfl) le_rfl
  have he' : err ≤ ((n:ℝ)^4+1)*x := by
    have u := mul_le_mul_of_nonneg_right cap ht
    have v := mul_le_mul_of_nonneg_left (show theta ≤ x by unfold x; linarith)
      (show 0 ≤ (n:ℝ)^4 by positivity)
    linarith [show low+q ≤ x by unfold x; linarith]
  have hb : (((Nat.sqrt n+1:ℕ):ℝ))^2 ≤ 4*(n:ℝ) := by exact_mod_cast s.board.2.1
  have hd : Rdag ≤ W*(4*(n:ℝ)^7*((n:ℝ)^4+1))*x := by
    apply board.trans
    calc
      _ ≤ W*(4*(n:ℝ))*(n:ℝ)^4*(n:ℝ)^2*(((n:ℝ)^4+1)*x) := by unfold W; gcongr
      _ = _ := by ring
  have hw' := mul_le_mul_of_nonneg_right hw hx
  have hm : Rdag+2*theta+psi ≤ W*(4*(n:ℝ)^7*((n:ℝ)^4+1)+3)*x := by
    linarith [show theta+psi ≤ x by unfold x; linarith]
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ _ := eliminateHigh a (by omega)
    _ ≤ 100*(n:ℝ)^5*(W*(4*(n:ℝ)^7*((n:ℝ)^4+1)+3)*x) := by gcongr
    _ = (100*(n:ℝ)^5*(4*(n:ℝ)^7*((n:ℝ)^4+1)+3))*W*x := by ring
    _ ≤ (n:ℝ)^32*W*((A+q/d)*d) := by
      have w0 : 0 ≤ W := by linarith
      gcongr
      exact (boardCost s).1
    _ = _ := by rw [(boardCost s).2]; unfold W d; ring

end PermExit1P3
