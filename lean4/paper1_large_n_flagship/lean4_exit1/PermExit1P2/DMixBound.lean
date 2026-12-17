module

public import PermExit1P2.DMixPattern
public import PermExit1P2.DPhysical
public import PermExit1P2.DModelFee

@[expose] public section
noncomputable section
namespace Perm86.P2.DMix
open Real Finset Module Submodule
open Ending Quad
universe u
variable {K : Type u} [Field K] {n m b d s j l : ℕ} {H U : Flags n}

def rel (V : Space K n s) (m j : ℕ) (H F : Flags n) :=
  dim (part H V (number F))/Nat.choose (m-H.card) (j-F.card)

def partMix (V : Space K n s) (U : Flags n) (m j : ℕ) (H F : Flags n) :=
  (∑ i ∈ U \ H, tau (part H V (number F)) i) /
    ((m-H.card:ℕ)*Nat.choose (m-H.card) (j-F.card):ℝ)

theorem relNorm (V : Space K n s) (hi : j+H.card ≤ m) :
    (∑ F ∈ H.powerset, pWeight m j H.card F.card * rel V m j H F) =
      dim V / m.choose j := by
  have q := partWeighted (m:=m) (x:=j) H V (fun _ => 1)
  simp only [mul_one,sumWeight] at q
  refine Eq.trans (sum_congr rfl ?_) q.symm
  intro F _
  have h : 0 < (Nat.choose (m-H.card) (j-F.card):ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  unfold pWeight rel
  rw [div_mul_div_comm,mul_comm (↑(_ : ℕ):ℝ) (dim _),mul_div_mul_right _ _ h.ne']

theorem relCap (v : Cursor K n s) (p : v.hits.card ≤ s)
    (hv : Supported v.R v.hits (v.pieces b)) (hs : H ⊆ v.Rᶜ)
    {F : Flags n} (hf : F ⊆ H) (hi : v.occupation+b+H.card ≤ v.m) :
    rel (v.pieces b) v.m (v.occupation+b) H F ∈ Set.Icc (0:ℝ) 1 := by
  have q := _root_.Perm86.P2.Lex.supportCap (supportPart hv H F)
  rw [(pinCard hs hf).1,(pinCard hs hf).2] at q
  have h : (Nat.choose (v.m-H.card) (v.occupation+b-F.card):ℝ) > 0 := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact ⟨by unfold rel dim;positivity,(div_le_one h).mpr (by
    rw [show s+b-(v.hits.card+F.card) = v.occupation+b-F.card by unfold Cursor.occupation;omega] at q
    exact q)⟩

theorem sumFees {α : Type} {S : Finset α} (p f τ : α → ℝ) (R y B : ℝ)
    (hp : ∑ i ∈ S, p i = 1) :
    ∑ i ∈ S, p i*(f i-R*Bill.fee n l y (f i) (τ i)-B) =
      (∑ i ∈ S, p i*f i) -
        (R*Bill.fee n l y (∑ i ∈ S, p i*f i) (∑ i ∈ S, p i*τ i) + B) := by
  simp only [Bill.fee,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,
    mul_left_comm (p _) R,mul_left_comm (p _) (Bill.costV _ _),
    mul_left_comm (p _) (Bill.costT _ _),← mul_sum,← sum_mul,hp,one_mul]
  ring

theorem mixMeanCap (v : Cursor K n s) (b : ℕ) (hh : H ⊆ v.Rᶜ)
    (hn : 2 ≤ n) (hm : n ≤ 2*(v.m-H.card)) :
    ∑ F ∈ H.powerset, pWeight v.m (v.occupation+b) H.card F.card *
      partMix (v.pieces b) v.Rᶜ v.m (v.occupation+b) H F ≤ 2*localMix b v := by
  have eq : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have a := weightedTau (v.pieces b) hh (by rw [eq];omega)
    (by rw [eq];have := v.remaining;omega) (v.occupation+b)
  rw [eq] at a
  exact a

variable [CharZero K] {W : Space K n d} {Z : Space K n (s+b+d)} {γ M R y : ℝ}

set_option maxHeartbeats 550000 in
theorem patternBound (v : Cursor K n s)
    (hn2 : 2 ≤ n) (hm : n ≤ 2*(v.m-H.card)) (hh : H ⊆ v.Rᶜ) (p : v.hits.card ≤ s)
    (hv : Supported v.R v.hits (v.pieces b))
    (lo : H.card ≤ v.occupation+b) (hi : v.occupation+(b+d)+H.card ≤ v.m)
    (room : (n:ℝ)/4 ≤ (v.m:ℝ)-(v.occupation+b:ℕ)-d)
    (hw : Tall.target W (v.Rᶜ \ H) γ)
    (hz : ∀ k, Transport.product W (part H (v.pieces b) k) ≤ part H Z k)
    (hd : 1 ≤ d) (pos : 0 < γ ∧ 0 < M) (ht : (Physical.pair d γ 16 M).2 ≤ n)
    (win : ∀ x ≤ H.card, P1.MomentWindow n (v.m-H.card) (v.occupation+b-x) d l 16 M)
    (hr : 0 ≤ R) (hy : 0 < y)
    (est : ∀ N j, P1.MomentWindow n N j d l 16 M → ∀ u τ : ℝ, 0 ≤ u → 0 ≤ τ →
      P1.relativeError N j l (Physical.pair d γ 16 M).1 u τ ≤ R * Bill.fee n l y u τ) :
    v.level b - (R*Bill.fee n l y (v.level b) (2*localMix b v) + 4*d*H.card/(n:ℝ)) ≤
      dim Z / v.m.choose (v.occupation+(b+d)) := by
  let a := v.occupation+b
  let j := v.m-H.card
  let u := rel (v.pieces b) v.m a H
  let z := rel Z v.m (a+d) H
  let T := partMix (v.pieces b) v.Rᶜ v.m a H
  let P (F : Flags n) := pWeight v.m a H.card F.card
  let B := 4*d*H.card/(n:ℝ)
  have hm' : v.Rᶜ.card = v.m := by rw [card_compl,Fintype.card_fin];rfl
  have one : ∑ F ∈ H.powerset, P F = 1 := by
    have h := weightsOne hh lo (by rw [hm'];omega)
    rw [hm'] at h
    exact h
  have first : ∑ F ∈ H.powerset, P F*u F = v.level b :=
    relNorm _ (by unfold a;omega)
  have last : ∑ F ∈ H.powerset, pWeight v.m (a+d) H.card F.card*z F =
      dim Z / v.m.choose (v.occupation+(b+d)) := by
    rw [← Nat.add_assoc]
    exact relNorm _ (by unfold a;omega)
  have eq : (v.R ∪ H)ᶜ = v.Rᶜ \ H := by ext;simp
  have num : (v.R ∪ H)ᶜ.card = j := by rw [eq,card_sdiff_of_subset hh,hm']
  obtain ⟨cx,ct⟩ := Bill.nonneg (show 1 ≤ n by omega) l
  have all (F : Flags n) (hF : F ∈ H.powerset) :
      P F * (u F - R*Bill.fee n l y (u F) (T F) - B) ≤
        pWeight v.m (a+d) H.card F.card * z F := by
    have r := mem_powerset.mp hF
    have x := card_le_card r
    have av : u F ∈ Set.Icc (0:ℝ) 1 := relCap v p hv hh r (by omega)
    have at' : 0 ≤ T F := div_nonneg (sum_nonneg fun _ _ => tau_nonneg _ _) (by positivity)
    have z₀ : 0 ≤ z F := by unfold z rel dim;positivity
    have e : 0 ≤ R*Bill.fee n l y (u F) (T F) :=
      mul_nonneg hr (add_nonneg (mul_nonneg cx (add_nonneg av.1 hy.le)) (mul_nonneg ct at'))
    apply payWeight (by omega : 0<n) room (by omega) lo x av.2 z₀ e
    have hsz : (v.hits ∪ F).card+(v.occupation+b-F.card)=s+b := by
      rw [(pinCard hh r).2]
      unfold Cursor.occupation at *
      omega
    have h := (Physical.pieceBound num (union_subset_union v.subset r) hsz
      (supportPart hv H F) (by rw [eq];exact hw) (hz _) hd ⟨pos.1,by norm_num,pos.2⟩ ht (win _ x)).1
    rw [eq] at h
    have h' := est _ _ (win _ x) (u F) (T F) av.1 at'
    refine (sub_le_sub (le_refl _) h').trans (h.trans_eq ?_)
    unfold z rel
    rw [show a+d-F.card=v.occupation+b-F.card+d by unfold a;omega]
  have pay := sum_le_sum all
  rw [sumFees P u T R y B one,first,last] at pay
  apply le_trans _ pay
  apply sub_le_sub le_rfl
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hr
  unfold Bill.fee
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mixMeanCap v b hh hn2 hm) ct)

end Perm86.P2.DMix
