module

public import PermExit1P3C.Core
public import PermExit1P3C.EvalBase
public import PermExit1P3C.NumericBase
public import PermExit1P3C.NumericT
public import PermExit1P3C.UpstreamHooks
public import PermExit1P3C.RunAndGrowth
public import PermExit1P3C.Assembly

@[expose] public section

namespace PermExit1P3C
open Module

universe u v

namespace ContactEdge

variable {K : Type u} [Field K] [CharZero K] {n : ℕ}
  {ι : Type v} [Fintype ι] {L : ι → Parent K n} {n2 : 2 ≤ n}
  {a : EvalFamily K n ι L n2} {m : ℕ}

/-- Pull the true differential pairing back to the columns of this family. -/
noncomputable def polarRead (a : EvalFamily K n ι L n2) (j : ℕ) :
    Hom K n j →ₗ[K] Module.Dual K (evalSpace K n a.tagged j) :=
  (a.π j).dualMap.comp (actPair K n j).flip

/-- Stronger than injectivity restricted to the lower target board. -/
theorem polar_injective (hc : ContactEdge a m) : Function.Injective (polarRead a m) := by
  intro p q h
  apply sub_eq_zero.mp
  apply actPair_right_nondeg
  intro f
  obtain ⟨x, rfl⟩ := hc.lower f
  rw [map_sub, sub_eq_zero]
  exact LinearMap.congr_fun h x

/-- Lift one vector of the lower joint kernel, keeping the same set of parents. -/
theorem lift_ker (hc : ContactEdge a m) (E : Finset ι) (hm : m + 1 ≤ n)
    (x : evalSpace K n a.tagged m) (hx : evalMap a E m (by omega) x = 0)
    (f : Op K n 1) :
    ∃ y, evalMap a E (m+1) hm y = 0 ∧
      (a.π (m+1) y).val.1 = f.val.1 * (a.π m x).val.1 := by
  obtain ⟨μ, hμ⟩ := hc.lift f
  refine ⟨μ x, ?_, ?_⟩
  · funext i
    apply Subtype.ext
    have h0 : act K n (a.e i.1 m x).val.1 (term K n (L i.1)).1 = 0 :=
      congrArg Subtype.val (congrFun hx i)
    change act K n (a.e i.1 (m+1) (μ x)).val.1 (term K n (L i.1)).1 = 0
    rw [(hμ x).1, opTransport_val, mulOp_val, act_mul, h0, map_zero]
  · rw [(hμ x).2, opTransport_val, mulOp_val]

theorem lift_missing (hc : ContactEdge a m) (E : Finset ι) (hm : m + 1 ≤ n)
    (x : evalSpace K n a.tagged m) (hx : evalMap a E m (by omega) x = 0)
    (f : Op K n 1) :
    ∃ y, evalMap a E (m+1) hm y = 0 ∧
      (targetMap a (m+1) hm y).1 = act K n f.val.1 (targetMap a m (by omega) x).1 := by
  obtain ⟨y, hy, he⟩ := hc.lift_ker E hm x hx f
  refine ⟨y, hy, ?_⟩
  change act K n (a.π (m+1) y).val.1 (target K n).1 =
    act K n f.val.1 (act K n (a.π m x).val.1 (target K n).1)
  rw [he, act_mul]

/-- The two membership conditions of the lifted contact space descend together.
The polar witness is multiplied by the same cell that differentiates the polynomial. -/
theorem polar_close (hc : ContactEdge a m) (E : Finset ι) (hm : m + 1 ≤ n)
    (g : Cell n) (p : Hom K n (m+1))
    (hB : polarRead a (m+1) p ∈ LinearMap.range (evalMap a E (m+1) hm).dualMap)
    (hP : ∃ q : Op K n (n-(m+1)), act K n q.val.1 (target K n).1 = p.1) :
    ∃ y : Hom K n m, y.1 = MvPolynomial.pderiv g p.1 ∧
      polarRead a m y ∈ LinearMap.range (evalMap a E m (by omega)).dualMap ∧
      ∃ q : Op K n (n-m), act K n q.val.1 (target K n).1 = y.1 := by
  let y := homTransport (show m+1-1 = m by omega)
    (diff K n 1 (m+1) (by omega) (opX K n g) p)
  have hy : y.1 = MvPolynomial.pderiv g p.1 := by
    change act K n (opX K n g).val.1 p.1 = _
    rw [opX_val, act_X]
  refine ⟨y, hy, ?_, ?_⟩
  · rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator] at hB ⊢
    intro x hx
    obtain ⟨z, hz, he⟩ := hc.lift_ker E hm x hx (opX K n g)
    have hh := hB z hz
    change (act K n (a.π (m+1) z).val.1 p.1).coeff 0 = 0 at hh
    change (act K n (a.π m x).val.1 y.1).coeff 0 = 0
    rw [he, mul_comm, act_mul, opX_val, act_X] at hh
    rw [hy]; exact hh
  · obtain ⟨q, hq⟩ := hP
    refine ⟨opTransport (by omega) (mulOp K n 1 (n-(m+1)) (opX K n g) q), ?_⟩
    rw [opTransport_val, mulOp_val, act_mul, hq, opX_val, act_X, hy]

end ContactEdge

namespace SquareTable

variable (K : Type u) [Field K]

/-- The four parents on a two-by-two board, each with two identical factors. -/
def rows (g : Cell 2) : Parent K 2 := fun _ h => if h = g then 1 else 0

theorem rows_ne (g : Cell 2) : term K 2 (rows K g) ≠ 0 := by
  apply (nonzeroProduct K 2 _).mpr
  intro t ht
  have := congrFun ht g
  simp [rows] at this

theorem rows_val (g : Cell 2) :
    (term K 2 (rows K g)).1 = MvPolynomial.monomial (Finsupp.single g 2) 1 := by
  have he : ∀ t, linearForm K 2 (rows K g t) = MvPolynomial.X g := by
    intro t
    unfold linearForm
    rw [Finset.sum_eq_single g]
    · simp [rows]
    · intro h _ hh
      simp [rows, hh]
    · simp
  change (∏ t, linearForm K 2 (rows K g t)) = _
  simp only [he, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    MvPolynomial.X_pow_eq_monomial]

noncomputable def readPure (g : Cell 2) (j : ℕ) : Op K 2 j →ₗ[K] K :=
  (MvPolynomial.lcoeff K (Finsupp.single g j)).comp
    ((MvPolynomial.homogeneousSubmodule (Cell 2) K j).subtype.comp (opToHom K 2 j).toLinearMap)

theorem pure_action (g : Cell 2) {j d : ℕ} (hj : j ≤ d) (f : Op K 2 j) :
    act K 2 f.val.1 (MvPolynomial.monomial (Finsupp.single g d) 1) =
      MvPolynomial.monomial (Finsupp.single g (d - j))
        (readPure K g j f * (d.descFactorial j : K)) := by
  have hfall : fallCoeff (Finsupp.single g j) (Finsupp.single g d) = d.descFactorial j := by
    unfold fallCoeff
    rw [Finset.prod_eq_single g]
    · simp
    · intro h _ hne
      rw [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne, Nat.descFactorial_zero]
    · simp
  change _ = MvPolynomial.monomial _ (f.val.1.coeff (Finsupp.single g j) * _)
  conv_lhs => rw [f.val.1.as_sum, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_eq_single (Finsupp.single g j)]
  · rw [act_monomial, ite_eq_left (Finsupp.single_le_single.mpr hj), ← Finsupp.single_tsub, hfall, mul_one]
  · intro α hα hne
    rw [act_monomial, ite_eq_right]
    intro hle
    apply hne
    have he : α = Finsupp.single g (α g) := by
      ext h
      by_cases hh : h = g
      · subst h; simp
      · have hx := hle h
        rw [Finsupp.single_eq_of_ne hh] at hx ⊢
        omega
    have hd : idxDeg α = j :=
      (MvPolynomial.mem_homogeneousSubmodule j _).mp f.val.2
        (MvPolynomial.mem_support_iff.mp hα)
    rw [he, idxDeg_single] at hd
    exact he.trans (congrArg (Finsupp.single g) hd)
  · intro h
    have hz := not_not.mp (mt MvPolynomial.mem_support_iff.mpr h)
    rw [act_monomial, hz]
    simp

/-- One coordinate for each actual image. Its embedding includes multiplicities. -/
noncomputable def embed (g : Cell 2) (j : ℕ) : K →ₗ[K] Hom K 2 (2 - j) :=
  LinearMap.toSpanSingleton K _ ((Nat.descFactorial 2 j : K) •
    homMonomial K _ (idxDeg_single g (2 - j)))

theorem embed_val (g : Cell 2) (j : ℕ) (x : K) :
    (embed K g j x).1 = MvPolynomial.monomial (Finsupp.single g (2 - j))
      (x * (Nat.descFactorial 2 j : K)) := by
  change x • ((Nat.descFactorial 2 j : K) •
    MvPolynomial.monomial (Finsupp.single g (2 - j)) (1 : K)) = _
  rw [smul_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

variable [CharZero K]

theorem embed_inj (g : Cell 2) (j : ℕ) (hj : j ≤ 2) : Function.Injective (embed K g j) := by
  intro x y h
  have he := congrArg (fun p : Hom K 2 (2-j) => p.1.coeff (Finsupp.single g (2-j))) h
  simp only [embed_val, MvPolynomial.coeff_monomial, ↓reduceIte] at he
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by interval_cases j <;> decide)) he

omit [CharZero K] in
theorem read_eval (g : Cell 2) (j : ℕ) (hj : j ≤ 2) (f : Op K 2 j) :
    embed K g j (readPure K g j f) = diff K 2 j 2 hj f (term K 2 (rows K g)) := by
  apply Subtype.ext
  rw [embed_val, diff_val, rows_val, pure_action K g hj]

noncomputable def pair : K ≃ₗ[K] Module.Dual K K :=
  (LinearEquiv.smulOfNeZero K K 2 (by norm_num)).trans
    (LinearMap.ringLmapEquivSelf K K K).symm

theorem pair_eval (i : Cell 2) (j : ℕ) (hj : j ≤ 2)
    (f : Op K 2 j) (g : Op K 2 (2 - j)) :
    pair K (readPure K i j f) (readPure K i (2 - j) g) =
      actPair K 2 j f (homTransport (Nat.sub_sub_self hj)
        (diff K 2 (2 - j) 2 (Nat.sub_le 2 j) g (term K 2 (rows K i)))) := by
  change readPure K i (2-j) g * (2 * readPure K i j f) =
    (act K 2 f.val.1 (diff K 2 (2-j) 2 (Nat.sub_le 2 j) g (term K 2 (rows K i))).1).coeff 0
  rw [diff_val, rows_val, pure_action K i (Nat.sub_le 2 j), Nat.sub_sub_self hj]
  have hm : ∀ x : K, MvPolynomial.monomial (Finsupp.single i j) x =
      x • MvPolynomial.monomial (Finsupp.single i j) (1 : K) := by
    intro x; rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, pure_action K i (le_refl j), MvPolynomial.coeff_smul]
  simp only [tsub_self, Finsupp.single_zero, MvPolynomial.coeff_monomial, ↓reduceIte, smul_eq_mul]
  have hh : (Nat.descFactorial 2 (2-j) : K) * (j.descFactorial j : K) = 2 := by
    norm_cast
    interval_cases j <;> decide
  linear_combination -(readPure K i (2-j) g * readPure K i j f) * hh

/-- Genuine first-derivative coverage, since the four gradients contain all coordinates. -/
theorem cover : T0 K 2 (Cell 2) (rows K) (by decide) := by
  intro p _
  let u := (linear K 2).symm p
  have hsum : p = ∑ g : Cell 2, u g • homMonomial K _ (idxDeg_single g 1) := by
    apply Subtype.ext
    have he : p.1 = linearForm K 2 u := (congrArg Subtype.val ((linear K 2).apply_symm_apply p)).symm
    rw [he, linearForm, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change _ = u g • MvPolynomial.monomial (Finsupp.single g 1) (1 : K)
    rw [← MvPolynomial.X_pow_eq_monomial, pow_one, MvPolynomial.smul_eq_C_mul]
  rw [hsum]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.mem_iSup_of_mem i
  refine ⟨(u i / 2) • opX K 2 i, ?_⟩
  change diff K 2 1 2 (by decide) ((u i / 2) • opX K 2 i) (term K 2 (rows K i)) = _
  rw [← read_eval K i]
  apply Subtype.ext
  rw [embed_val, map_smul]
  have hx : readPure K i 1 (opX K 2 i) = 1 := by
    change (opX K 2 i).val.1.coeff (Finsupp.single i 1) = 1
    rw [opX_val, MvPolynomial.coeff_X]; simp
  change MvPolynomial.monomial (Finsupp.single i 1) _ =
    u i • MvPolynomial.monomial (Finsupp.single i 1) (1 : K)
  rw [hx, MvPolynomial.smul_monomial, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    show Nat.descFactorial 2 1 = 2 by decide, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num)]

variable {ι : Type v} [Fintype ι] {L : ι → Parent K 2}

theorem board (L : ι → Parent K 2) (j : ℕ) (hj : j ≤ 2) :
    finrank K (LinearMap.range (targetMap (ordinary K 2 ι L le_rfl) j hj)) =
      (Cbin 2 j) ^ 2 := by
  interval_cases j
  · exact targetMap_ord_deg0_finrank K 2 ι L le_rfl
  · change finrank K (LinearMap.range ((diff K 2 1 2 (by decide)).flip (target K 2))) = _
    rw [LinearMap.finrank_range_of_inj (target_deg1_injective K 2 _),
      (opToHom K 2 1).finrank_eq, ← (linear K 2).finrank_eq, finrank_pi]
    simp [Cell, Cbin]
  · let T := (diff K 2 2 2 le_rfl).flip (target K 2)
    change finrank K (LinearMap.range T) = 1
    have hup := (LinearMap.range T).finrank_le
    change finrank K (LinearMap.range T) ≤ finrank K (Hom K 2 0) at hup
    rw [← (opToHom K 2 0).finrank_eq, finrank_op_zero] at hup
    apply Nat.le_antisymm hup
    by_contra! h
    have hz := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp
      (show finrank K (LinearMap.range T) = 0 by omega))
    apply target_ne_zero K 2
    apply actPair_right_nondeg
    intro f
    have hf : act K 2 f.val.1 (target K 2).1 = 0 :=
      congrArg Subtype.val (show T f = 0 by rw [hz]; rfl)
    change (act K 2 f.val.1 (target K 2).1).coeff 0 = 0
    simp [hf]

theorem board_sum (a : EvalFamily K 2 ι L le_rfl) (E : Finset ι) (j : ℕ) (hj : j ≤ 2)
    (hsur : Function.Surjective (a.π j)) :
    RRank a E j hj + cRank a E j hj = (Cbin 2 j) ^ 2 := by
  have hrange : LinearMap.range (targetMap a j hj) =
      LinearMap.range (targetMap (ordinary K 2 ι L le_rfl) j hj) := by
    ext p
    simp only [LinearMap.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a.π j x, rfl⟩
    · rintro ⟨f, rfl⟩
      obtain ⟨x, hx⟩ := hsur f
      exact ⟨x, by change diff K 2 j 2 hj (a.π j x) (target K 2) = _; rw [hx]; rfl⟩
  rw [(contact_eq a E j hj).2, hrange, board]

theorem first_edge (a : EvalFamily K 2 ι L le_rfl) (E : Finset ι) (hc : ContactEdge a 0) :
    cRank a E 1 (by decide) ≤ 4 * cRank a E 0 (by decide) := by
  have h0 : RRank a E 0 (by decide) + cRank a E 0 (by decide) = 1 :=
    board_sum K a E 0 (by decide) hc.lower
  have h1 : RRank a E 1 (by decide) + cRank a E 1 (by decide) = 4 :=
    board_sum K a E 1 (by decide) hc.upper
  by_cases hz : cRank a E 0 (by decide) = 0
  · let U := fun j (hj : j ≤ 2) =>
      LinearMap.range ((targetMap a j hj).domRestrict (LinearMap.ker (evalMap a E j hj)))
    have he : U 0 (by decide) = LinearMap.range (targetMap a 0 (by decide)) := by
      apply Submodule.eq_of_le_of_finrank_le
      · rintro _ ⟨x, rfl⟩; exact ⟨x.1, rfl⟩
      · rw [← (contact_eq a E 0 (by decide)).2, hz, add_zero]
        exact le_rfl
    have ht : target K 2 ∈ U 0 (by decide) := by
      rw [he]
      obtain ⟨x, hx⟩ := hc.lower (opOne K 2)
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change act K 2 (a.π 0 x).val.1 (target K 2).1 = (target K 2).1
      rw [hx, opOne_val, act_one]
    obtain ⟨x, hx⟩ := ht
    have hxt : (targetMap a 0 (by decide) x.val).1 = (target K 2).1 := congrArg Subtype.val hx
    have hle : LinearMap.range (targetMap a 1 (by decide)) ≤ U 1 (by decide) := by
      rintro _ ⟨z, rfl⟩
      obtain ⟨y, hy, hty⟩ := hc.lift_missing E (by decide) x.1 x.2 (a.π 1 z)
      rw [hxt] at hty
      exact ⟨⟨y, hy⟩, Subtype.ext hty⟩
    have hh : finrank K (LinearMap.range (targetMap a 1 (by decide))) ≤
        RRank a E 1 (by decide) := Submodule.finrank_mono hle
    rw [← (contact_eq a E 1 (by decide)).2] at hh
    omega
  · omega

theorem second_edge (a : EvalFamily K 2 ι L le_rfl) (E : Finset ι) (hc : ContactEdge a 1) :
    4 * cRank a E 2 le_rfl ≤ cRank a E 1 (by decide) := by
  have h1 : RRank a E 1 (by decide) + cRank a E 1 (by decide) = 4 :=
    board_sum K a E 1 (by decide) hc.lower
  have h2 : RRank a E 2 le_rfl + cRank a E 2 le_rfl = 1 :=
    board_sum K a E 2 le_rfl hc.upper
  by_cases hz : RRank a E 2 le_rfl = 0
  · unfold RRank at hz
    have hk := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
    have hr : RRank a E 1 (by decide) = 0 := by
      unfold RRank
      rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      apply LinearMap.ext
      intro x
      change targetMap a 1 (by decide) x.1 = 0
      apply actPair_right_nondeg K 2 1
      intro f
      obtain ⟨y, hy, hty⟩ := hc.lift_missing E le_rfl x.1 x.2 f
      have ht : targetMap a 2 le_rfl y = 0 := LinearMap.congr_fun hk ⟨y, hy⟩
      change (act K 2 f.val.1 (targetMap a 1 (by decide) x.1).1).coeff 0 = 0
      rw [← hty, ht]
      simp
    omega
  · omega

omit [CharZero K] in
theorem rows_dependent (i : Cell 2) : ¬ LinearIndependent K (rows K i) := by
  intro h
  exact (show (0 : Fin 2) ≠ 1 by decide) (h.injective (show rows K i 0 = rows K i 1 by rfl))

/-- In the normalized basis 1, e₁+e₂, 2e₁e₂, both the slot image and the true
quotient have one coordinate on each of the three physical levels. -/
noncomputable def hooks : SlotHooks K 2 (Cell 2) (rows K) le_rfl where
  Phi _ _ := K
  instAddPhi _ _ := inferInstance
  instModPhi _ _ := inferInstance
  instFinPhi _ _ := inferInstance
  Qi _ _ := K
  instAddQi _ _ := inferInstance
  instModQi _ _ := inferInstance
  instFinQi _ _ := inferInstance
  quotMap _ _ := LinearMap.id
  quotMap_surjective _ _ := Function.surjective_id
  readMap i j _ := readPure K i j
  embQi i j _ := embed K i j
  embQi_injective := embed_inj K
  embQi_readMap := read_eval K
  mulPhi i j := if j = 0 then (LinearMap.mul K K).comp (readPure K i 2) else 0
  innerDim _ _ := 0
  outerDim _ j := Cbin 2 j - 1
  innerDim_eq _ _ _ := Nat.zero_add _
  outerDim_eq _ j hj := by
    rw [finrank_self]
    exact Nat.sub_add_cancel (Nat.choose_pos hj)
  pair_true _ _ _ := pair K
  pair_true_eval := pair_eval K
  board_rank_eq := board K (rows K)
  FullAt P := LinearIndependent K P
  FullAt_width i hi := (rows_dependent K i hi).elim
  FullAt_Htrue i _ _ hi := (rows_dependent K i hi).elim
  FullAt_doubleShadow _ _ i _ hi := (rows_dependent K i hi).elim
  widthBoundH _ j hj := by
    simp only [finrank_self]
    interval_cases j <;> decide
  contactDelete a E j hj _ _ hc := by
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · norm_num
      exact first_edge K a E hc
    · norm_num
      exact second_edge K a E hc
  lowSide _ j hj _ _ v hv := by
    rw [finrank_self] at hv
    have hC : 1 ≤ Cbin 2 j := Nat.choose_pos hj
    have hpos : (0 : ℝ) < (Cbin 2 j : ℝ) := by exact_mod_cast hC
    have hμ := muHat_nonneg (x := (v : ℝ) / (Cbin 2 j : ℝ)) (by positivity)
      ((div_le_one hpos).mpr (by exact_mod_cast le_trans hv hC))
    simp only [Nat.add_zero, Nat.mul_zero]
    exact ⟨le_trans hv hC, by linarith⟩

theorem contact_one :
    cRank (ordinary K 2 (Cell 2) (rows K) le_rfl) Finset.univ 1 (by decide) = 4 := by
  let a := ordinary K 2 (Cell 2) (rows K) le_rfl
  have hr : RRank a Finset.univ 1 (by decide) = 0 := by
    unfold RRank
    rw [Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    apply LinearMap.ext
    intro x
    let f : Op K 2 1 := x.1
    have hz : ∀ i, readPure K i 1 f = 0 := by
      intro i
      apply embed_inj K i 1 (by decide)
      rw [read_eval K i 1 (by decide), map_zero]
      exact congrFun (LinearMap.mem_ker.mp x.2) ⟨i, Finset.mem_univ _⟩
    have hf : f = 0 := by
      apply (opToHom K 2 1).injective
      apply (linear K 2).symm.injective
      rw [map_zero, map_zero]
      exact funext hz
    change targetMap a 1 (by decide) f = 0
    rw [hf]
    exact map_zero (targetMap a 1 (by decide))
  have h := board_sum K a Finset.univ 1 (by decide) (ordinary_pi_surjective _)
  rw [hr, zero_add] at h
  exact h

/-- A physical nonzero table with a first-derivative cover and positive contact
on both ends of the ordinary 0 → 1 edge. No upstream data are assumed. -/
theorem nonzero_slotHooks :
    (∀ i, term K 2 (rows K i) ≠ 0) ∧ T0 K 2 (Cell 2) (rows K) (by decide) ∧
    Nonempty (SlotHooks K 2 (Cell 2) (rows K) le_rfl) ∧
    cRank (ordinary K 2 (Cell 2) (rows K) le_rfl) Finset.univ 0 (by decide) = 1 ∧
    cRank (ordinary K 2 (Cell 2) (rows K) le_rfl) Finset.univ 1 (by decide) = 4 := by
  refine ⟨rows_ne K, cover K, ⟨hooks K⟩, ?_, contact_one K⟩
  let a := ordinary K 2 (Cell 2) (rows K) le_rfl
  have h : cRank a Finset.univ 1 (by decide) ≤ 4 * cRank a Finset.univ 0 (by decide) := by
    have hv : a.valid 0 := Nat.zero_le _
    have hw : a.valid 1 := show 1 ≤ 2 by decide
    have hc := (hooks K).contactDelete a Finset.univ 1 (by decide) hv hw
      (ordinary_contact 0 (by decide) hv hw)
    norm_num at hc
    exact hc
  have h0 : RRank a Finset.univ 0 (by decide) + cRank a Finset.univ 0 (by decide) = 1 :=
    board_sum K a Finset.univ 0 (by decide) (ordinary_pi_surjective _)
  have h1 : cRank a Finset.univ 1 (by decide) = 4 := contact_one K
  change cRank a Finset.univ 0 (by decide) = 1
  omega

end SquareTable
end PermExit1P3C
end
