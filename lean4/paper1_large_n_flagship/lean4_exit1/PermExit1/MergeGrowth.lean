module

public import PermExit1.MergeDual
public import PermExit1.MergeSlots

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
@[expose] public section
noncomputable section
namespace Perm86.Merge
open PermExit1 Finset Module LinearMap
universe u v
variable {K : Type u} [Field K] {n j : ℕ} {ι : Type v} [Fintype ι]


open PermExit1P3C P2 Real
def arm (a : Fin 2) : PermExit1P3C.ArmT := if a = 0 then .ordArm else .tagArm

theorem bandSource (W : TWindowBounds n) (α : PermExit1P3C.ArmT) (ha : j ∈ bandSources n α) :
    2 ≤ j ∧ j+2 ≤ n ∧
    |(j:ℝ)-n/2| ≤ 4*power n 3 4+2 ∧ |((n-j-2:ℕ):ℝ)-n/2| ≤ 4*power n 3 4+4 := by
  simp only [bandSources,armSources,mem_filter,Finset.mem_range] at ha
  have last := W.last α
  have he := (W.heads α).1
  exact ⟨by omega,by omega,W.source α j ha.2 (by omega) ha.1.2⟩

variable [CharZero K] (W : TWindowBounds n) (L : ι → PermExit1.Parent K n) (h : 2 ≤ n)
    (i : ι) (nz : ∀ t, L i t ≠ 0)

include W in
theorem endNear (α : PermExit1P3C.ArmT) : |(endDeg n α:ℤ)-↑(n/2:ℕ)| ≤ 1 := by
  have e := W.ends.1
  unfold midR at e
  rw [abs_le]
  split_ifs at e <;> cases α <;> simp only [Prod.mk.injEq] at e <;> omega

def localAt (hj : j+2 ≤ n) (win : window n j) (Y : Space K n j) :
    LocalInput (Ground.bridge K n) (L i) h where
  nz := nz
  endpoints a := endDeg n (arm a)
  complement := W.ends.2.2.1
  near a := endNear W _
  heads a := headDeg n (arm a)
  least a := by
    change IsLeast {j | n/2 ≤ j+uRad n ∧ j%2 = endDeg n (arm a)%2} _
    have u := alignUp_le (n/2-uRad n) (endDeg n (arm a))
    have m := alignUp_mod2 (n/2-uRad n) (endDeg n (arm a))
    simp only [headDeg,midR,IsLeast,Set.mem_ofPred_eq,mem_lowerBounds]
    exact ⟨⟨by omega,m⟩,fun x hx => by omega⟩
  legal a := ⟨(W.heads _).1,by have := W.last (arm a); omega⟩
  s := j
  valid := ⟨hj,win⟩
  Y_in := Y

theorem sameBill (hj : j+2 ≤ n) (win : window n j) (Y : Space K n j) :
    (localAt W L h i nz hj win Y).B = entranceLoss n (slots L h) i := by
  let A := localAt W L h i nz hj win Y
  have e (a : Fin 2) : (Ground.bridge K n).phi (L i) (A.heads a) =
      Phi (L i) (A.heads a) (A.head_le a) := dite_eq_left (A.head_le a)
  change A.B = _
  unfold LocalInput.B entranceLoss
  simp only [e,Fin.sum_univ_two,sum_armT,Nat.cast_add]
  rfl

include W nz in
theorem excludesTest (hn : Ground.start.{u} ≤ n)
    (ns : ¬SmallClosedBand n (slots L h) i) (hj : j+2 ≤ n)
    (win : window n j) (Y : Space K n j) : ¬Test2 (L i) := by
  intro t
  have b := (Ground.application hn (localAt W L h i nz hj win Y)).1 t
  apply ns
  intro α s hs
  have hw : s ≤ n ∧ window n s := by
    rcases mem_insert.mp hs with rfl|hs
    · have a := W.last α
      have z := (bandSource W α (mem_bandSources_lastSrc n W α)).2.2.1
      have e : (endDeg n α:ℝ) = (lastSrc n α:ℝ)+2 := by exact_mod_cast a.1.symm
      refine ⟨by omega,?_⟩
      unfold window
      rw [abs_le] at z ⊢
      constructor <;> linarith
    · have a := bandSource W α hs
      exact ⟨by omega,by unfold window; linarith [a.2.2.1]⟩
  have sm := b s hw.2
  have eq : (Ground.bridge K n).phi (L i) s = Phi (L i) s hw.1 := dite_eq_left hw.1
  rw [eq,density,dim] at sm
  have pos : (0:ℝ) < n.choose s := by exact_mod_cast Nat.choose_pos hw.1
  rw [show (-(12:ℝ)) = ((-12:ℤ):ℝ) by norm_num, Real.rpow_intCast]
  exact (div_le_iff₀ pos).mp sm

include W nz in
theorem compare (hn : Ground.start.{u} ≤ n)
    (fail : ¬Test2 (L i)) (hj : j+2 ≤ n) (win : window n j) (Y : Space K n j) :
    density Y - big.{u}*log n/n ≤ density (prodAt (J_i (L i) h) Y) ∧
    (entranceLoss n (slots L h) i < power n (-1) 8 → density Y ≤ 3/4 →
      (1+1/(n:ℝ)^2)*density Y - density (prodAt (J_i (L i) h) Y) ≤
        entranceLoss n (slots L h) i/(n:ℝ)^2) := by
  have a := (Ground.application hn (localAt W L h i nz hj win Y)).2 fail
  rw [sameBill] at a
  rw [big_eq hn,one_div]
  simpa only [zpow_neg,zpow_ofNat] using! a

theorem highDensity {N B y z : ℝ} (hn : 3 ≤ N) (hb : 0 ≤ B) (sb : B < 1)
    (u : y ≤ 1) (restrictHalf : ∃ w : ℝ, 1/3 ≤ w ∧ (1+1/N^2)*w-z ≤ B/N^2)
    (ref : 1-z ≤ 3/4 → (1+1/N^2)*(1-z)-(1-y) ≤ B/N^2) :
    muHat y/(2*N^2)-B/N^2 ≤ z-y := by
  have hp : 0 < N := by linarith
  obtain ⟨w,lo,b⟩ := restrictHalf
  have q : 1/4 < z := by
    field_simp at b
    by_contra! nh
    nlinarith [mul_le_mul_of_nonneg_right (show 1/12 ≤ w-z by linarith) (sq_nonneg N)]
  have low := ref (by linarith)
  have k := muHat_le_one_sub y
  field_simp at low ⊢
  nlinarith [mul_le_mul_of_nonneg_right low (sq_nonneg N),
    mul_le_mul_of_nonneg_right k (sq_nonneg N),mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ N^2-1 by nlinarith),mul_nonneg hb (sq_nonneg N)]

include nz W in
theorem growth (hn : Ground.start.{u} ≤ n) (fail : ¬Test2 (L i))
    (α : PermExit1P3C.ArmT) (ha : j ∈ bandSources n α) (Y : Space K n j)
    (sm : entranceLoss n (slots L h) i < power n (-1) 8) :
    muHat (density Y)/(2*(n:ℝ)^2)-entranceLoss n (slots L h) i/(n:ℝ)^2 ≤
      density (prodAt (J_i (L i) h) Y) - density Y := by
  obtain ⟨lj,hj,s,t⟩ := bandSource W α ha
  have hw : window n j := by unfold window; linarith
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast W.n3
  have hp : (0:ℝ) < n := by linarith
  have cy := densityCap Y
  by_cases cap : density Y ≤ 3/4
  · have small := (compare W L h i nz hn fail hj hw Y).2 sm cap
    have b := muHat_le_self (density Y)
    field_simp at small ⊢
    linarith [cy.1]
  let J := J_i (L i) h
  have size : 2 ≤ finrank K (P2.Layer K n j) := by
    rw [show finrank K (P2.Layer K n j) = n.choose j from layer_finrank K n j]
    have le := Nat.choose_le_choose j (show j+1 ≤ n by omega)
    rw [Nat.choose_succ_self_right] at le
    omega
  obtain ⟨X,_,lo,hi,sub⟩ := PermExit1P3.halfInside (prodAt (j:=j) J) (prodMono J) Y
    (by rw [densityEq]; exact lt_of_not_ge cap) size
  rw [densityEq] at lo hi
  rw [densityEq,densityEq] at sub
  have m := (compare W L h i nz hn fail hj hw X).2 sm hi
  have sb := sm.trans_le (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : (1:ℝ) ≤ n) (by norm_num : (-1:ℝ)/8 ≤ 0))
  have hb : 0 ≤ entranceLoss n (slots L h) i := by unfold entranceLoss; positivity
  apply highDensity hn3 hb sb cy.2 ⟨_,lo,(sub_le_sub_left sub _).trans m⟩
  obtain ⟨D,dual,inc⟩ := reflected J Y hj
  rw [← dual]
  intro hd
  have win : window n (n-(j+2)) := by unfold window; rw [← Nat.sub_sub]; linarith
  exact (sub_le_sub_left inc _).trans ((compare W L h i nz hn fail (by omega) win D).2 sm hd)

end Perm86.Merge
