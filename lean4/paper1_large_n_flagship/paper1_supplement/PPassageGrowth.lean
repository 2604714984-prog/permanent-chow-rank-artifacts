import PPassagePosition

/-! The local estimates evaluated on the physical pair of scalar bands.
The comparison and reflection argument follows Perm86.Merge, with both
heads and endpoints taken from the scalar band. -/
noncomputable section
namespace Paper1.Passage
open PermExit1 Module Finset Perm86.P2 Perm86.Merge
open PermExit1.RootSide
open PermExit1P3 (WWindowBounds endW threshold mu)
universe u v
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {K : Type u} [Field K] [CharZero K] {n j : ℕ} {ι : Type v}
    (W : WWindowBounds n) (P : PermExit1.Parent K n) (n2 : 2 ≤ n) (nz : ∀ t, P t ≠ 0)

def armOf (a : Fin 2) : Bool := if a = 0 then false else true

def scalarInput (hj : j + 2 ≤ n) (win : window n j) (Y : Space K n j) :
    LocalInput (Ground.bridge K n) P n2 where
  nz := nz
  endpoints a := endW n (armOf a)
  complement := (bands W).ends
  near a := by have := end_bounds n (armOf a); rw [abs_le]; omega
  heads a := head n (armOf a)
  least a := by
    change IsLeast {j | n / 2 ≤ j + PermExit1P3.radius n ∧ j % 2 = endW n (armOf a) % 2}
      (head n (armOf a))
    have m := end_bounds n (armOf a)
    simp only [head, PermExit1P3.headAt, PermExit1P3.align, IsLeast, Set.mem_ofPred_eq,
      mem_lowerBounds]
    exact ⟨⟨by omega,by omega⟩,fun x hx => by omega⟩
  legal a := head_bounds W _
  s := j
  valid := ⟨hj,win⟩
  Y_in := Y

theorem same_charge (hj : j + 2 ≤ n) (win : window n j) (Y : Space K n j) :
    (scalarInput W P n2 nz hj win Y).B = B P := by
  let A := scalarInput W P n2 nz hj win Y
  have e (a : Fin 2) : (Ground.bridge K n).phi P (A.heads a) =
      Phi P (A.heads a) (A.head_le a) := dite_eq_left (A.head_le a)
  change A.B = _
  unfold LocalInput.B B
  simp only [e, Fin.sum_univ_two]
  have part (a : Fin 2) :
      ((finrank K (inner P (A.heads a) (A.head_le a)) : ℝ) +
      finrank K (outer P (A.heads a) (A.head_le a))) /
      (2 * (n.choose (A.heads a) : ℝ)) = avg P (A.heads a) := by
    unfold avg rho
    rw [dite_eq_left (A.head_le a), dite_eq_left (A.head_le a)]
    simp only [root]
    rw [← add_div, div_div, mul_comm (2 : ℝ)]
    rfl
  exact congrArg₂ (· + ·) (part 0) (part 1)

include W nz in
theorem scalar_compare (hn : Ground.start.{u} ≤ n)
    (fail : ¬Test2 P) (hj : j + 2 ≤ n) (win : window n j) (Y : Space K n j) :
    density Y - big.{u} * Real.log n / n ≤ density (prodAt (J_i P n2) Y) ∧
    (B P < power n (-1) 8 → density Y ≤ 3 / 4 →
      (1 + 1 / (n : ℝ)^2) * density Y - density (prodAt (J_i P n2) Y) ≤
        B P / (n : ℝ)^2) := by
  have a := (Ground.application hn (scalarInput W P n2 nz hj win Y)).2 fail
  rw [same_charge] at a
  rw [big_eq hn, one_div]
  simpa only [zpow_neg,zpow_ofNat] using! a

include W nz in
theorem scalar_growth (hn : Ground.start.{u} ≤ n) (fail : ¬Test2 P)
    (lj : 2 ≤ j) (hj : j + 2 ≤ n) (s : |(j : ℝ) - n / 2| ≤ 4 * power n 3 4 + 2)
    (t : |((n - j - 2 : ℕ) : ℝ) - n / 2| ≤ 4 * power n 3 4 + 4)
    (Y : Space K n j) (sm : B P < power n (-1) 8) :
    mu (density Y) / (2 * (n : ℝ)^2) - B P / (n : ℝ)^2 ≤
      density (prodAt (J_i P n2) Y) - density Y := by
  have hw : window n j := by unfold window; linarith
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast W.n3
  have hp : (0 : ℝ) < n := by linarith
  have cy := densityCap Y
  by_cases cap : density Y ≤ 3 / 4
  · have small := (scalar_compare W P n2 nz hn fail hj hw Y).2 sm cap
    have h : mu (density Y) ≤ density Y := min_le_left _ _
    field_simp at small ⊢
    linarith [cy.1]
  let J := J_i P n2
  have size : 2 ≤ finrank K (Perm86.P2.Layer K n j) := by
    rw [show finrank K (Perm86.P2.Layer K n j) = n.choose j from layer_finrank K n j]
    have le := Nat.choose_le_choose j (show j + 1 ≤ n by omega)
    rw [Nat.choose_succ_self_right] at le
    omega
  obtain ⟨X,_,lo,hi,sub⟩ := PermExit1P3.halfInside (prodAt (j := j) J) (prodMono J) Y
    (by rw [densityEq]; exact lt_of_not_ge cap) size
  rw [densityEq] at lo hi
  rw [densityEq,densityEq] at sub
  have m := (scalar_compare W P n2 nz hn fail hj hw X).2 sm hi
  have sb := sm.trans_le (Real.rpow_le_one_of_one_le_of_nonpos
    (by linarith : (1 : ℝ) ≤ n) (by norm_num : (-1 : ℝ) / 8 ≤ 0))
  apply highDensity hn3 (B_unit P).1 sb cy.2 ⟨_,lo,(sub_le_sub_left sub _).trans m⟩
  obtain ⟨D,dual,inc⟩ := reflected J Y hj
  rw [← dual]
  intro hd
  have win : window n (n - (j + 2)) := by unfold window; rw [← Nat.sub_sub]; linarith
  exact (sub_le_sub_left inc _).trans
    ((scalar_compare W P n2 nz hn fail (by omega) win D).2 sm hd)

include W in
theorem physical_step (L : ι → PermExit1.Parent K n) (h : 2 ≤ n) (E : Finset ι) (i : ι)
    (nonzero : ∀ t, L i t ≠ 0) (hn : Ground.start.{u} ≤ n) (fail : ¬Test2 (L i))
    (k : Fin (count n)) (s : RootSide) :
    let j := degree n k
    0 ≤ delta L h E i s j + big.{u} * Real.log n / n ∧
    (B (L i) < threshold n →
      mu (v L h E i j + rho (L i) s j) / (2 * (n : ℝ)^2) ≤
        delta L h E i s j + B (L i) / (n : ℝ)^2) := by
  dsimp only
  set j := degree n k
  obtain ⟨lj,hj,_,sw,tw⟩ := bounds W k
  have hj' : j ≤ n := by omega
  let Y := lift (L i) j hj' s (Vij (ordinary L h) E i j hj')
  let Z := lift (L i) (j + 2) hj s (Nij (ordinary L h) E i (j + 2) hj)
  have le : prodAt (J_i (L i) h) Y ≤ Z := Submodule.map₂_le.mpr
    (fun y hy x hx => multiplyLift_readings (ordinary L h) E i j hj' hj hj' hj s x hx y hy)
  have y : density Y = v L h E i j + rho (L i) s j := v_lift _ _ _ _ _ _ _
  have z : density Z - density Y = delta L h E i s j := by
    unfold Z Y delta g
    rw [v_lift,b_lift]
    ring
  rw [←z, ←y]
  constructor
  · have win : window n j := by unfold window; linarith
    have e := (scalar_compare W (L i) h nonzero hn fail hj win Y).1.trans (densityMono le)
    linarith
  · intro sm
    apply sub_le_iff_le_add.mp
    exact (scalar_growth W (L i) h nonzero hn fail lj hj sw tw Y sm).trans
      (sub_le_sub (densityMono le) le_rfl)

end Paper1.Passage
