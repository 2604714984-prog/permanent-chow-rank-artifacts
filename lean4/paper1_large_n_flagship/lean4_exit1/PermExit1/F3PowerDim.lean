module

public import PermExit1.F3Rows

@[expose] public section
noncomputable section
namespace PermExit1.F3
open Module LinearMap Finset Bridge

variable {K : Type*} [Field K] {n : ℕ} {L : Parent K n} {V : Ambient K n}
    {hn : 1 ≤ n}

theorem slotProjection (sub : V ≤ lineSpace L hn) :
    ∃ H : Sites n, H.card = finrank K V ∧ ∀ i ∈ H, ∃ w ∈ V, ∀ T ⊆ H, w T = unit K {i} T := by
  let e (i : Fin n) : Dual K V := (LinearMap.proj ({i} : Sites n)).domRestrict V
  have degree (x : V) (T : Sites n) (ht : T.card ≠ 1) : x.val T = 0 := by
    obtain ⟨v,_,hv⟩ := sub x.property
    rw [← hv,embedLayer_ne _ _ ht]
  obtain ⟨H,hH,_,hs⟩ := pivots e (by
    intro x hx
    apply Subtype.ext
    funext T
    by_cases ht : T.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ht
      exact hx i
    exact degree x T ht)
  refine ⟨H,hH,?_⟩
  intro i hi
  obtain ⟨w,hw⟩ := hs (Pi.single ⟨i,hi⟩ 1)
  refine ⟨w,w.property,?_⟩
  intro T t
  by_cases ht : T.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp ht
    have h := congrFun hw ⟨j,t (mem_singleton_self _)⟩
    simpa [evalAt,e,unit,Pi.single_apply,Subtype.ext_iff] using h
  have ne : T ≠ {i} := by rintro rfl;exact ht (card_singleton _)
  simp [degree w T ht,unit,ne]

theorem projectWord {H : Sites n}
    (hs : ∀ i ∈ H, ∃ w ∈ V, ∀ T ⊆ H, w T = unit K {i} T)
    (S : Sites n) (s : S ⊆ H) :
    ∃ w ∈ slotPower V S.card, ∀ T ⊆ H, w T = unit K S T := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨unit K ∅,Submodule.subset_span (Set.mem_singleton _),fun _ _ ↦ rfl⟩
  | @insert i S hi ih =>
    obtain ⟨x,hx,ex⟩ := hs i (s (mem_insert_self ..))
    obtain ⟨y,hy,ey⟩ := ih ((subset_insert ..).trans s)
    rw [card_insert_of_notMem hi,slotSucc]
    refine ⟨sqMul x y,Submodule.apply_mem_map₂ _ hx hy,?_⟩
    intro T t
    have eq : unit K (insert i S) = sqMul (unit K {i}) (unit K S) := by
      rw [sqMul_basis];simp [mulBasis,hi]
    rw [eq,sqMul_apply,sqMul_apply]
    exact sum_congr rfl fun U h ↦ congrArg₂ (·*·) (ex U ((mem_powerset.mp h).trans t))
      (ey _ (sdiff_subset.trans t))

theorem powerDim (sub : V ≤ lineSpace L hn) (d : ℕ) :
    (finrank K V).choose d ≤ finrank K (slotPower V d) := by
  obtain ⟨H,hH,hs⟩ := slotProjection sub
  let I := ↥(powersetCard d H)
  have ex (S : I) : ∃ w ∈ slotPower V d, ∀ T ⊆ H, w T = unit K S.val T := by
    obtain ⟨s,a⟩ := mem_powersetCard.mp S.property
    have q := projectWord hs S.val s
    rw [a] at q
    exact q
  choose w hw ew using ex
  have h := triangular (fun S ↦ (⟨w S,hw S⟩ : slotPower V d))
    (LinearMap.id : slotPower V d →ₗ[K] slotPower V d)
    (fun S ↦ (LinearMap.proj S.val).domRestrict (slotPower V d)) (fun _ ↦ 0)
    (by intro x hx i;rw [show x = 0 from hx,map_zero])
    (by
      intro S
      change w S S.val ≠ 0
      rw [ew S S.val (mem_powersetCard.mp S.property).1]
      simp [unit])
    (by
      intro S T ht
      change w T S.val ≠ 0 at ht
      rw [ew T S.val (mem_powersetCard.mp S.property).1] at ht
      exact Or.inl (Subtype.ext (by by_contra ne;simp [unit,ne] at ht)))
  simpa only [I,Fintype.card_coe,card_powersetCard,hH] using h.trans (finrank_range_le _)

theorem powerHom (sub : V ≤ lineSpace L hn) (d : ℕ) :
    slotPower V d ≤ range (embedLayer (K := K) (I := Fin n) (j := d)) := by
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = unit K (∅ : Sites n))
    exact ⟨_,singleWord (⟨∅,rfl⟩ : Sub (Fin n) 0)⟩
  | succ d ih =>
    rw [slotSucc,convComm]
    apply Submodule.map₂_le.mpr
    intro x hx y hy
    obtain ⟨a,rfl⟩ := ih hx
    obtain ⟨b,_,rfl⟩ := sub hy
    exact ⟨layerMul a b,embedLayer_layerMul _ _⟩

theorem powerAbsorbs (sub : V ≤ lineSpace L hn) (n2 : 2 ≤ n)
    (h : convolve (slotPower V 5) (lineSpace L hn) ≤ slotPower (graded (J_i L n2)) 3) :
    (finrank K V).choose 5 ≤ finrank K (absorbers L n2 5) := by
  rw [((absorbers L n2 5).equivMapOfInjective _ embedLayer_injective).finrank_eq]
  refine (powerDim sub _).trans (Submodule.finrank_mono ?_)
  intro x hx
  obtain ⟨z,rfl⟩ := powerHom sub 5 hx
  refine ⟨z,(Submodule.mem_iInf _).mpr ?_,rfl⟩
  intro y
  rw [Submodule.mem_comap,comp_apply,sqMul_comm]
  exact Submodule.map₂_le.mp h _ hx _ ⟨y.val,y.property,rfl⟩

theorem fiveDensity {s : ℕ} (large : 64000*16 ≤ n) (hs : n ≤ 64*s) :
    etaZ * (n:ℚ)^5 ≤ s.choose 5 := by
  have b : n^5 ≤ 128^5 * ((120:ℕ) * s.choose 5) := by
    rw [show 120 = Nat.factorial 5 from by decide,← Nat.descFactorial_eq_factorial_mul_choose]
    have e : n ≤ 128*(s-4) := by omega
    refine (Nat.pow_le_pow_left e 5).trans ?_
    rw [mul_pow]
    apply Nat.mul_le_mul_left
    norm_num [Nat.descFactorial,pow_succ']
    repeat' apply Nat.mul_le_mul
    all_goals first | exact Nat.sub_le _ _ | exact Nat.sub_le_sub_left (by decide) _
  have r : (n:ℚ)^5 ≤ 128^5 * (120 * (s.choose 5:ℚ)) := by exact_mod_cast b
  unfold etaZ
  norm_num
  linarith

theorem concentrated [CharZero K] (n2 : 2 ≤ n) (o : Bool) (i a : Fin n)
    (large : 64000*16 ≤ n)
    (r : n + 64 * width L hn ≤ 64 * (finrank K (range (rowCombo L o i)) +
      finrank K ↥(range (rowCombo L o i) ⊔ colSide L o i n2 a))) :
    etaZ * (n:ℚ)^5 ≤ finrank K (absorbers L n2 5) := by
  obtain ⟨V,hv,dim,h⟩ := onCross L o i n2 a
  exact (fiveDensity (s := finrank K V) large (by omega)).trans (by
    exact_mod_cast powerAbsorbs hv n2 h)

end PermExit1.F3
