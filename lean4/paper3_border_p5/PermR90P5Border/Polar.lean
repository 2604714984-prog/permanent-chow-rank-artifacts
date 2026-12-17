module

public import PermR90P5Border.AllNBorderAndLifting

/-! Physical polar matrices on a common integral evaluation grid. -/

@[expose] public section
noncomputable section
namespace PermR90P5Border.Bridge
open Rank Expansion Finset Module LinearMap
variable {n m d : ℕ} {R S : Type*} [CommRing R] [CommRing S] {K : Type*} [Field K]

/-- The same finite set is used over the fraction field, the valuation ring
and the residue field. It contains all 0-1 probes on matchings of every size. -/
abbrev Grid (n : ℕ) := Cell n → Fin (n+1)

def gridVar (R : Type*) [CommRing R] (i b : Grid n) (g : Cell n) : Polynomial R :=
  Polynomial.C ((i g).val : R) * Polynomial.X + Polynomial.C ((b g).val : R)

def polar (d : ℕ) (P : MvPolynomial (Cell n) R) (i b : Grid n) : R :=
  (MvPolynomial.aeval (gridVar R i b) P).coeff d

theorem map_polar (φ : R →+* S) (d : ℕ) (P : MvPolynomial (Cell n) R) (i b : Grid n) :
    φ (polar d P i b) = polar d (MvPolynomial.map φ P) i b := by
  have h : (Polynomial.mapRingHom φ).comp
        (MvPolynomial.aeval (gridVar R i b)).toRingHom =
      (MvPolynomial.aeval (gridVar S i b)).toRingHom.comp (MvPolynomial.map φ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro g
      simp [gridVar]
  unfold polar
  rw [← Polynomial.coeff_map]
  exact congrArg (fun p : Polynomial S => p.coeff d) (DFunLike.congr_fun h P)

def subprodVec (v : Parent K n) (s : Finset (Fin n)) (i : Grid n) : K :=
  ∏ j ∈ s, ∑ g, v j g * (i g).val

theorem grid_linear (i b : Grid n) (v : Cell n → K) :
    MvPolynomial.aeval (gridVar K i b) (linear K n v).val =
      Polynomial.C (∑ g, v g * (i g).val) * Polynomial.X +
      Polynomial.C (∑ g, v g * (b g).val) := by
  rw [linear_apply,map_sum,map_sum,map_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro g _
  simp only [map_smul,MvPolynomial.aeval_X,gridVar,map_mul,Polynomial.smul_eq_C_mul]
  ring

theorem polar_prod (d : ℕ) (x y : Fin n → K) :
    (∏ j, (Polynomial.C (x j) * Polynomial.X + Polynomial.C (y j))).coeff d =
      ∑ s : Level n d, (∏ j ∈ s.val, x j) * ∏ j ∈ s.valᶜ, y j := by
  rw [prod_add,← Polynomial.lcoeff_apply,map_sum]
  have he (s : Finset (Fin n)) :
      Polynomial.lcoeff K d ((∏ j ∈ s, Polynomial.C (x j)*Polynomial.X) *
        ∏ j ∈ univ \ s, Polynomial.C (y j)) =
        if s.card = d then (∏ j ∈ s, x j) * ∏ j ∈ sᶜ, y j else 0 := by
    rw [Polynomial.lcoeff_apply,prod_mul_distrib,prod_const,← map_prod,← map_prod,
      mul_right_comm,← map_mul,Polynomial.coeff_C_mul_X_pow]
    by_cases hs : s.card = d <;> simp [hs,Ne.symm,compl_eq_univ_sdiff]
  simp_rw [he]
  rw [← sum_filter]
  exact sum_subtype _ (by simp) _

theorem polar_term (d : ℕ) (v : Parent K n) (i b : Grid n) :
    polar d (term v).val i b =
      ∑ s : Level n d, subprodVec v s.val i * subprodVec v s.valᶜ b := by
  rw [polar,term_apply,map_prod]
  simp_rw [grid_linear]
  exact polar_prod (n := n) (K := K) d _ _

theorem polar_table (d : ℕ) (T : Table K n m) (i b : Grid n) :
    polar d (tableValue T) i b = ∑ t, ∑ s : Level n d,
      subprodVec (T.L t) s.val i * (T.w t * subprodVec (T.L t) s.valᶜ b) := by
  simp only [polar,tableValue,PermR90P5Border.eval,Submodule.coe_sum,
    Submodule.coe_smul_of_tower,← Polynomial.lcoeff_apply,map_sum,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro t _
  rw [Polynomial.lcoeff_apply,← polar,polar_term,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem polar_target_prod (K : Type*) [Field K] (d : ℕ) (i b : Grid n) :
    polar d (target K n).val i b =
    ∑ r : Level n d, ∑ σ : Equiv.Perm (Fin n),
      (∏ j ∈ r.val, ((i (j,σ j)).val : K)) * ∏ j ∈ r.valᶜ, ((b (j,σ j)).val : K) := by
  rw [polar,target_apply,map_sum,← Polynomial.lcoeff_apply,map_sum,sum_comm (s := (univ : Finset (Level n d)))]
  apply sum_congr rfl
  intro σ _
  simp only [map_prod,MvPolynomial.aeval_X,gridVar,Polynomial.lcoeff_apply]
  exact polar_prod (n := n) (K := K) d _ _

/-- Every board coordinate is the actual subpermanent on the given rows
and columns, evaluated on the same grid as the polar matrix. -/
abbrev Matching (r c : Finset (Fin n)) := ↥r ≃ ↥c

def boardVec (K : Type*) [Field K] (r c : Finset (Fin n)) (i : Grid n) : K :=
  ∑ f : Matching r c, ∏ j : ↥r, ((i (j.val,(f j).val)).val : K)

def splitIndex (r : Finset (Fin n)) : ↥r ⊕ ↥(rᶜ) ≃ Fin n :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquiv (Equiv.refl (Fin n))
    (p := fun j => j ∈ rᶜ) (q := fun j => j ∉ r) (fun _ => mem_compl))).trans
    (Equiv.sumCompl (· ∈ r))

def glueMatching (r c : Finset (Fin n)) (f : Matching r c × Matching rᶜ cᶜ) :
    Equiv.Perm (Fin n) :=
  (((splitIndex r).symm.trans (Equiv.sumCongr f.1 f.2)).trans (splitIndex c))

theorem glue_left (r c : Finset (Fin n)) (f : Matching r c × Matching rᶜ cᶜ) (j : ↥r) :
    glueMatching r c f j.val = (f.1 j).val := by
  change glueMatching r c f (splitIndex r (.inl j)) = _
  rw [glueMatching,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem glue_right (r c : Finset (Fin n)) (f : Matching r c × Matching rᶜ cᶜ) (j : ↥(rᶜ)) :
    glueMatching r c f j.val = (f.2 j).val := by
  change glueMatching r c f (splitIndex r (.inr j)) = _
  rw [glueMatching,Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem glue_injective (r c : Finset (Fin n)) : Function.Injective (glueMatching r c) := by
  intro f f' h
  apply Prod.ext
  · apply Equiv.ext
    intro j
    exact Subtype.ext ((glue_left r c f j).symm.trans (h ▸ glue_left r c f' j))
  · apply Equiv.ext
    intro j
    exact Subtype.ext ((glue_right r c f j).symm.trans (h ▸ glue_right r c f' j))

def columnLevel (r : Level n d) (σ : Equiv.Perm (Fin n)) : Level n d :=
  ⟨r.val.map σ.toEmbedding, by rw [card_map,r.property]⟩

theorem columnLevel_iff (r c : Level n d) (σ : Equiv.Perm (Fin n)) :
    columnLevel r σ = c ↔ ∀ j, j ∈ r.val ↔ σ j ∈ c.val := by
  constructor
  · rintro rfl j
    simp [columnLevel]
  · intro h
    apply Subtype.ext
    ext j
    simp [columnLevel,mem_map_equiv,h]

theorem glue_level (r c : Level n d) (f : Matching r.val c.val × Matching r.valᶜ c.valᶜ) :
    columnLevel r (glueMatching r.val c.val f) = c := by
  rw [columnLevel_iff]
  intro j
  by_cases hj : j ∈ r.val
  · rw [glue_left r.val c.val f ⟨j,hj⟩]
    exact iff_of_true hj (f.1 ⟨j,hj⟩).property
  · rw [glue_right r.val c.val f ⟨j,mem_compl.mpr hj⟩]
    exact iff_of_false hj (mem_compl.mp (f.2 ⟨j,mem_compl.mpr hj⟩).property)

theorem glue_surjective (r c : Level n d) (σ : Equiv.Perm (Fin n)) (h : columnLevel r σ = c) :
    ∃ f, glueMatching r.val c.val f = σ := by
  let h₁ := (columnLevel_iff r c σ).mp h
  have h₂ : ∀ j, j ∈ r.valᶜ ↔ σ j ∈ c.valᶜ :=
    fun j => by rw [mem_compl, mem_compl, h₁]
  let f : Matching r.val c.val × Matching r.valᶜ c.valᶜ :=
    ⟨Equiv.subtypeEquiv σ h₁, Equiv.subtypeEquiv σ h₂⟩
  refine ⟨f, Equiv.ext fun j => ?_⟩
  by_cases hj : j ∈ r.val
  · exact glue_left r.val c.val f ⟨j,hj⟩
  · exact glue_right r.val c.val f ⟨j,mem_compl.mpr hj⟩

theorem boardVec_mul (K : Type*) [Field K] (r c : Level n d) (i b : Grid n) :
    boardVec K r.val c.val i * boardVec K r.valᶜ c.valᶜ b =
      ∑ σ : Equiv.Perm (Fin n) with columnLevel r σ = c,
        (∏ j ∈ r.val, ((i (j,σ j)).val : K)) * ∏ j ∈ r.valᶜ, ((b (j,σ j)).val : K) := by
  unfold boardVec
  simp_rw [sum_mul,mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun (f : Matching r.val c.val) (g : Matching r.valᶜ c.valᶜ) =>
    (∏ j : ↥r.val, ((i (j.val,(f j).val)).val : K)) *
    ∏ j : ↥(r.valᶜ), ((b (j.val,(g j).val)).val : K))]
  apply sum_bij (fun f _ => glueMatching r.val c.val f)
  · exact fun f _ => mem_filter.mpr ⟨mem_univ _,glue_level r c f⟩
  · exact fun _ _ _ _ h => glue_injective _ _ h
  · intro σ hσ
    obtain ⟨f,hf⟩ := glue_surjective r c σ (mem_filter.mp hσ).2
    exact ⟨f,mem_univ _,hf⟩
  · intro f _
    congr 1
    · rw [prod_subtype r.val (p := fun j => j ∈ r.val) (F := inferInstance) (fun _ => Iff.rfl)]
      simp only [glue_left]
    · rw [prod_subtype r.valᶜ (p := fun j => j ∈ r.valᶜ) (F := inferInstance) (fun _ => Iff.rfl)]
      simp only [glue_right]

def frontVec (K : Type*) [Field K] (p : Boards n d) := boardVec K p.1.val p.2.val

def backVec (K : Type*) [Field K] (p : Boards n d) := boardVec K p.1.valᶜ p.2.valᶜ

theorem polar_target (K : Type*) [Field K] (d : ℕ) (i b : Grid n) :
    polar d (target K n).val i b =
      ∑ p : Boards n d, frontVec K p i * backVec K p b := by
  rw [polar_target_prod,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro r _
  simp only [frontVec,backVec,boardVec_mul]
  exact (sum_fiberwise_of_maps_to (g := columnLevel r) (fun _ _ => mem_univ _) _).symm

/-- Evaluation on one matching in the board isolates its coordinate. -/
def gridProbe (r : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (g : Cell n) : Fin (n+1) :=
  if g.1 ∈ r ∧ σ g.1 = g.2 then ⟨1,Nat.succ_lt_succ ((Nat.zero_le _).trans_lt g.1.isLt)⟩ else 0

theorem gridProbe_cast (K : Type*) [Field K] (r : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (g : Cell n) : ((gridProbe r σ g).val : K) = if g.1 ∈ r ∧ σ g.1 = g.2 then 1 else 0 := by
  unfold gridProbe
  split <;> simp

theorem probe_diag (K : Type*) [Field K] (r c : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ∀ j, j ∈ r ↔ σ j ∈ c) : boardVec K r c (gridProbe r σ) = 1 := by
  let f : Matching r c := Equiv.subtypeEquiv σ h
  rw [boardVec,sum_eq_single_of_mem f (mem_univ _)]
  · exact prod_eq_one fun j _ => by rw [gridProbe_cast, ite_eq_left ⟨j.property,rfl⟩]
  · intro t _ ht
    by_contra hb
    apply ht
    apply Equiv.ext
    intro j
    apply Subtype.ext
    by_contra hj
    apply hb
    exact prod_eq_zero (mem_univ j) (by
      rw [gridProbe_cast, ite_eq_right (fun hc => hj hc.2.symm)])

theorem probe_only (K : Type*) [Field K] (r c s t : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (h : ∀ j, j ∈ r ↔ σ j ∈ c) (hs : r.card ≤ s.card) (ht : c.card ≤ t.card)
    (hprobe : boardVec K s t (gridProbe r σ) ≠ 0) : s = r ∧ t = c := by
  by_contra hn
  apply hprobe
  apply sum_eq_zero
  intro f _
  by_contra hf
  have hm (j : ↥s) : j.val ∈ r ∧ σ j.val = (f j).val := by
    by_contra hj
    exact hf (prod_eq_zero (mem_univ j) (by rw [gridProbe_cast, ite_eq_right hj]))
  apply hn
  constructor
  · exact eq_of_subset_of_card_le (fun j hj => (hm ⟨j,hj⟩).1) hs
  · apply eq_of_subset_of_card_le _ ht
    intro k hk
    obtain ⟨j,hj⟩ := f.surjective ⟨k,hk⟩
    have e : σ j.val = k := (hm j).2.trans (congrArg Subtype.val hj)
    rw [← e]
    exact (h j.val).mp (hm j).1

theorem front_independent (K : Type*) [Field K] (n d : ℕ) :
    LinearIndependent K (frontVec K (n := n) (d := d)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h p
  have hp := congrFun h (gridProbe p.1.val (Flatten.pair p))
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply,frontVec] at hp
  rw [sum_eq_single_of_mem p (mem_univ _),probe_diag K p.1.val p.2.val _
    (fun j => (Flatten.matched p j).symm),mul_one] at hp
  · exact hp
  · intro q _ hq
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨h₁,h₂⟩ := probe_only K p.1.val p.2.val q.1.val q.2.val _
      (fun j => (Flatten.matched p j).symm) (by rw [p.1.property,q.1.property])
      (by rw [p.2.property,q.2.property]) hn
    exact hq (Prod.ext (Subtype.ext h₁) (Subtype.ext h₂))

theorem back_independent (K : Type*) [Field K] (n d : ℕ) :
    LinearIndependent K (backVec K (n := n) (d := d)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h p
  have hp := congrFun h (gridProbe p.1.valᶜ (Flatten.pair p))
  have hm (j : Fin n) : j ∈ p.1.valᶜ ↔ Flatten.pair p j ∈ p.2.valᶜ := by
    rw [mem_compl,mem_compl,Flatten.matched]
  simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply,backVec] at hp
  rw [sum_eq_single_of_mem p (mem_univ _),probe_diag K _ _ _ hm,mul_one] at hp
  · exact hp
  · intro q _ hq
    apply mul_eq_zero_of_right
    by_contra hn
    obtain ⟨h₁,h₂⟩ := probe_only K p.1.valᶜ p.2.valᶜ q.1.valᶜ q.2.valᶜ _ hm
      (by rw [card_compl,card_compl,p.1.property,q.1.property])
      (by rw [card_compl,card_compl,p.2.property,q.2.property]) hn
    exact hq (Prod.ext (Subtype.ext (compl_injective h₁)) (Subtype.ext (compl_injective h₂)))

def polarW (K : Type*) [Field K] (n d : ℕ) : Submodule K (Grid n → K) :=
  Submodule.span K (Set.range (frontVec K (n := n) (d := d)))

def polarZ (K : Type*) [Field K] (n d : ℕ) : Submodule K (Grid n → K) :=
  Submodule.span K (Set.range (backVec K (n := n) (d := d)))

theorem finrank_polarW (K : Type*) [Field K] (n d : ℕ) :
    finrank K (polarW K n d) = (n.choose d)^2 := by
  rw [polarW,finrank_span_eq_card (front_independent K n d)]
  simp only [Boards,Fintype.card_prod,level_size,pow_two]

theorem finrank_polarZ (K : Type*) [Field K] (n d : ℕ) :
    finrank K (polarZ K n d) = (n.choose d)^2 := by
  rw [polarZ,finrank_span_eq_card (back_independent K n d)]
  simp only [Boards,Fintype.card_prod,level_size,pow_two]

def polarTheta (K : Type*) [Field K] (n d : ℕ) :
    Dual K (Grid n → K) →ₗ[K] (Grid n → K) where
  toFun f := ∑ p : Boards n d, f (frontVec K p) • backVec K p
  map_add' f g := by simp only [LinearMap.add_apply,add_smul,sum_add_distrib]
  map_smul' a f := by simp only [LinearMap.smul_apply,smul_eq_mul,mul_smul,smul_sum,RingHom.id_apply]

theorem polar_value (K : Type*) [Field K] (n d : ℕ)
    (f : Dual K (Grid n → K)) (b : Grid n) :
    polarTheta K n d f b = ∑ i, coordinates f i * polar d (target K n).val i b := by
  simp only [polarTheta,coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    polar_target,mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset (Grid n)))]
  simp_rw [← sum_mul,coordinates_apply]

theorem polar_ker (K : Type*) [Field K] (n d : ℕ) :
    ker (polarTheta K n d) = (polarW K n d).dualAnnihilator := by
  ext f
  rw [mem_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro hf w hw
    have h : ∀ p : Boards n d, f (frontVec K p) = 0 :=
      Fintype.linearIndependent_iff.mp (back_independent K n d) (fun p => f (frontVec K p)) hf
    have hle : polarW K n d ≤ ker f := Submodule.span_le.mpr
      (Set.range_subset_iff.mpr (fun p => mem_ker.mpr (h p)))
    exact mem_ker.mp (hle hw)
  · intro h
    apply sum_eq_zero
    intro p _
    rw [h _ (Submodule.subset_span (Set.mem_range_self p)),zero_smul]

theorem polar_range (K : Type*) [Field K] (n d : ℕ) :
    range (polarTheta K n d) ≤ polarZ K n d := by
  rintro _ ⟨f,rfl⟩
  apply Submodule.sum_mem
  intro p _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

end PermR90P5Border.Bridge

